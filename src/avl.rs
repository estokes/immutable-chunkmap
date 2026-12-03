use crate::chunk::{Chunk, Loc, MutUpdate, Update, UpdateChunk};
use alloc::{
    sync::{Arc, Weak},
    vec::Vec,
};
use arrayvec::ArrayVec;
use core::{
    borrow::Borrow,
    cmp::{max, min, Eq, Ord, Ordering, PartialEq, PartialOrd},
    default::Default,
    fmt::{self, Debug, Formatter},
    hash::{Hash, Hasher},
    iter,
    marker::PhantomData,
    mem,
    ops::{Bound, Deref, Index, Range, RangeBounds, RangeFull},
    ptr::{self, NonNull},
    slice,
};

#[cfg(feature = "pool")]
use core::{
    cell::Cell,
    mem::{ManuallyDrop, MaybeUninit},
    sync::atomic::{AtomicUsize, Ordering as AOrdering},
};
#[cfg(feature = "pool")]
use poolshark::{
    local::{insert_raw, take},
    location_id, Discriminant, IsoPoolable, Poolable,
};
#[cfg(feature = "pool")]
use std::{
    boxed::Box,
    collections::BTreeMap,
    sync::{Mutex, MutexGuard},
};

// until we get 128 bit machines with exabytes of memory
const MAX_DEPTH: usize = 64;

/// Bound on the RE-ENTRANT depth of node destruction. A map whose
/// keys or values themselves contain maps drops re-entrantly — each
/// nesting level's K/V drop calls back into [`Node::drop`] — so the
/// Rust stack consumed is proportional to the VALUE nesting depth,
/// not the (chunked, shallow) AVL height: ~100k nesting levels
/// overflow a 2MiB thread stack in drop glue. Past this many
/// re-entrant frames a node is moved to the global deferred queue
/// instead, and the OUTERMOST drop frame destroys the queue
/// iteratively, bounding stack use for arbitrary nesting. Requires
/// std, so it is implemented for the `pool` configuration; the plain
/// no_std configuration keeps the recursive drop.
#[cfg(feature = "pool")]
const MAX_DROP_DEPTH: usize = 256;

#[cfg(feature = "pool")]
std::thread_local! {
    // const-init with no drop glue: std registers NO TLS destructor
    // for this cell, so on native-TLS platforms it stays accessible
    // even while other TLS destructors run during thread teardown —
    // the guard keeps working for maps dropped by TLS destructors.
    static DROP_DEPTH: Cell<usize> = const { Cell::new(0) };
}

/// A deferred node: its monomorphized destructor and the leaked box.
/// Type-erased so one queue serves every `K, V, SIZE` instantiation.
///
/// Entries never actually move between threads — only the owning
/// thread takes its tag's bucket (K and V may be non-'static, and the
/// same-stack lifetime argument of [`drop_deferred_node`] only holds
/// on the thread that pushed) — which is why the `Send` impl is sound.
#[cfg(feature = "pool")]
struct Deferred(unsafe fn(*mut ()), *mut ());

#[cfg(feature = "pool")]
unsafe impl Send for Deferred {}

/// The deferred-drop queue, bucketed by owner tag (the address of the
/// owning thread's DROP_DEPTH cell). Global rather than thread-local:
/// pushes only happen past MAX_DROP_DEPTH re-entrant frames — a
/// degenerate case, so the mutex is not on any hot path (the per-drop
/// probe is the relaxed load of DROP_DEFERRED_LEN) — and a global
/// queue keeps working during thread teardown, when a TLS queue's own
/// destructor may already have run (dropping a deep map from another
/// TLS destructor then recursed unbounded). Bucketing lets the drain
/// take its ENTIRE bucket in one mutex op and destroy the entries
/// outside the lock, in push order.
#[cfg(feature = "pool")]
static DROP_DEFERRED: Mutex<BTreeMap<usize, Vec<Deferred>>> = Mutex::new(BTreeMap::new());

/// Cheap emptiness probe so an outermost drop with nothing deferred
/// never touches the mutex. Relaxed suffices: only the pushing thread
/// drains its own entries, and it sees its own increments in program
/// order.
#[cfg(feature = "pool")]
static DROP_DEFERRED_LEN: AtomicUsize = AtomicUsize::new(0);

#[cfg(feature = "pool")]
fn deferred_lock() -> MutexGuard<'static, BTreeMap<usize, Vec<Deferred>>> {
    // a poisoned queue is structurally intact and MUST still be
    // drained — leaking it would strand erased lifetimes
    match DROP_DEFERRED.lock() {
        Ok(g) => g,
        Err(e) => e.into_inner(),
    }
}

/// Monomorphized destructor for a deferred node.
///
/// SAFETY: `p` must be a `Box<Node<K, V, SIZE>>` leaked by the defer
/// path in [`Node::drop`] for exactly this `K, V, SIZE`. The lifetime
/// erasure is sound because the owning thread's entries are fully
/// drained before its outermost `Node::drop` frame returns — normally
/// or by unwinding (the [`DepthGuard`]) — so every borrow a deferred
/// node could hold is still live further down the same stack.
#[cfg(feature = "pool")]
unsafe fn drop_deferred_node<K: Ord + Clone, V: Clone, const SIZE: usize>(p: *mut ()) {
    drop(Box::from_raw(p as *mut Node<K, V, SIZE>))
}

/// Restores DROP_DEPTH and, at the outermost frame, drains the
/// deferred queue. An RAII guard rather than straight-line code in
/// [`Node::drop`] so it also runs when a K/V destructor panics:
/// unwinding out with the depth inflated would permanently disable
/// the outermost drain on this thread, leaking the queued nodes — or
/// worse, handing them to a LATER unrelated drop after their erased
/// lifetimes may have ended.
#[cfg(feature = "pool")]
struct DepthGuard {
    depth: usize,
    tag: usize,
}

#[cfg(feature = "pool")]
impl Drop for DepthGuard {
    fn drop(&mut self) {
        let _ = DROP_DEPTH.try_with(|d| d.set(self.depth));
        if self.depth == 0 && DROP_DEFERRED_LEN.load(AOrdering::Relaxed) > 0 {
            drain_deferred(self.tag)
        }
    }
}

/// Destroy every deferred node pushed by this thread. Runs only at
/// the outermost drop frame — including while it is unwinding —
/// because the queued pointers must not outlive it (see
/// [`drop_deferred_node`]).
///
/// The depth is HELD AT 1 for the duration so a drained node's own
/// drop (entering at depth 1) never sees 0 and never drains NESTED
/// inside this loop: every deferred node is destroyed by this frame's
/// loop and the stack stays flat. A nested drain grows the stack by a
/// few frames per deferred entry — linear in the total nesting depth,
/// which is exactly the overflow this machinery exists to prevent.
///
/// Each round takes the tag's ENTIRE bucket in one mutex op and
/// destroys the entries outside the lock, in push order (a stable,
/// deterministic drop order); destruction can re-enter and defer
/// deeper nodes, opening a fresh bucket, so the loop runs until the
/// bucket stays absent.
///
/// Each entry is destroyed under `catch_unwind` so a panicking K/V
/// destructor can neither strand later entries in the queue (their
/// erased lifetimes end when this frame's caller resumes) nor
/// double-panic the process when several entries panic. The first
/// panic resumes once the queue is empty; later ones are dropped, and
/// if a panic is already unwinding through this frame the resume is
/// suppressed entirely — resuming would double-panic and abort.
#[cfg(feature = "pool")]
fn drain_deferred(tag: usize) {
    let _ = DROP_DEPTH.try_with(|d| d.set(1));
    let mut panic = None;
    loop {
        // NOT `while let`: a match scrutinee's temporaries live through
        // the body, so the guard would be held while entries are
        // destroyed — and a drained entry's drop that defers a deeper
        // node re-locks the queue → same-thread deadlock. The `let`
        // ends the guard's life before the destroy loop.
        let Some(batch) = deferred_lock().remove(&tag) else {
            break;
        };
        DROP_DEFERRED_LEN.fetch_sub(batch.len(), AOrdering::Relaxed);
        for Deferred(f, p) in batch {
            let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unsafe {
                f(p)
            }));
            if let Err(e) = r {
                if panic.is_none() {
                    panic = Some(e)
                }
            }
        }
    }
    let _ = DROP_DEPTH.try_with(|d| d.set(0));
    if let Some(e) = panic {
        if !std::thread::panicking() {
            std::panic::resume_unwind(e)
        }
    }
}

fn pack_height_and_size(height: u8, size: usize) -> u64 {
    let size = size as u64;
    assert!((size & 0x00ffffff_ffffffff) == size);
    ((height as u64) << 56) | size
}

/// What a node holds in a tree and not in the pool
#[cfg(feature = "pool")]
#[derive(Clone)]
#[repr(C)]
struct Live<K: Ord + Clone, V: Clone, const SIZE: usize> {
    elts: Chunk<K, V, SIZE>,
    min_key: K,
    max_key: K,
}

#[cfg(feature = "pool")]
#[derive(Debug)]
#[repr(C)]
pub(crate) struct NodeInner<K: Ord + Clone, V: Clone, const SIZE: usize> {
    // initialized exactly when height_and_size > 0
    live: MaybeUninit<Live<K, V, SIZE>>,
    left: Tree<K, V, SIZE>,
    right: Tree<K, V, SIZE>,
    height_and_size: u64,
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Clone for NodeInner<K, V, SIZE> {
    fn clone(&self) -> Self {
        Self {
            live: MaybeUninit::new(self.live().clone()),
            left: self.left.clone(),
            right: self.right.clone(),
            height_and_size: self.height_and_size,
        }
    }
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Drop for NodeInner<K, V, SIZE> {
    fn drop(&mut self) {
        unsafe { self.reset() }
    }
}

#[cfg(not(feature = "pool"))]
#[derive(Clone, Debug)]
pub(crate) struct NodeInner<K: Ord + Clone, V: Clone, const SIZE: usize> {
    elts: Chunk<K, V, SIZE>,
    min_key: K,
    max_key: K,
    left: Tree<K, V, SIZE>,
    right: Tree<K, V, SIZE>,
    height_and_size: u64,
}

#[cfg(feature = "pool")]
pub(crate) struct Node<K: Ord + Clone, V: Clone, const SIZE: usize>(
    ManuallyDrop<Arc<NodeInner<K, V, SIZE>>>,
);

#[cfg(not(feature = "pool"))]
pub(crate) struct Node<K: Ord + Clone, V: Clone, const SIZE: usize>(
    Arc<NodeInner<K, V, SIZE>>,
);

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Poolable for Node<K, V, SIZE> {
    fn capacity(&self) -> usize {
        1
    }

    fn empty() -> Self {
        let n = NodeInner {
            live: MaybeUninit::zeroed(),
            left: Tree::Empty,
            right: Tree::Empty,
            height_and_size: 0,
        };
        Node(ManuallyDrop::new(Arc::new(n)))
    }

    fn really_dropped(&mut self) -> bool {
        unreachable!()
    }

    fn reset(&mut self) {
        unreachable!()
    }
}

// XCR claude for claude: [bug/medium] With `pool`, a map whose key type is zero-sized
// shares a node pool with maps and sets whose nodes are a different size, and a
// node taken from that pool is used past the end of its allocation. poolshark's
// `ULayout::new_layout` encodes a type of size 0 and alignment 1 as 0, which is
// also `ULayout::empty`, so `Discriminant::add_param` leaves the slot free and the
// next parameter takes it: `new_p2_size::<(), u64, 8>` and
// `new_p2_size::<u64, (), 8>` are the same discriminant, while
// `NodeInner<(), u64, 8>` is 32 bytes and `NodeInner<u64, (), 8>` is 48. Repro:
//     let m: Map<(), u64, 8> = [((), 1)].into_iter().collect();
//     drop(m);
//     let s: Set<u64, 8> = [1, 2, 3].into_iter().collect();
// Under `cargo +nightly miri run --features pool`: "constructing invalid value of
// type &ArcInner<NodeInner<u64, (), 8>>: encountered a dangling reference (going
// beyond the bounds of its allocation)", in `Tree::create`. Without `pool` it
// prints `{1, 2, 3}`. A set is `V = ()` and is fine among other sets and maps; it
// takes a zero-sized key to collide with one. `Chunk` uses the same discriminant;
// its two layouts are the same size and I did not test whether that is enough.
// The cause is in poolshark. Either it gives a zero-sized parameter an encoding
// of its own, or this crate sets `DISCRIMINANT` to `None` when
// `size_of::<K>() == 0`, for `Node` and `Chunk`. Yours to pick. (pool-zst-01)
// 2026-12-02 claude: Eric ruled (2026-12-02): "Your poolshark fix is
// straightforward and I accept it", and after seeing that a node holds two keys
// and no values, so its size depends on which parameter is zero sized, agreed the
// write past the end is real. poolshark 0.2.11 has the fix (444d437 there: the
// alignment codes run 1 to 5, so no parameter encodes as an empty slot) and is
// published.
// 2026-12-02 claude: Nothing in this crate changed but the requirement: `pool` asks
// for poolshark 0.2.11 in Cargo.toml.
// `tests::contract::a_zero_sized_key_has_pools_of_its_own` asserts that `Node<(),
// u64, 8>` and `Node<u64, (), 8>` have different discriminants (and the two chunks
// likewise), then drops a `Map<(), u64, 8>` and builds a `Set<u64, 8>`. Built
// against poolshark 0.2.10 it fails, both discriminants printing as [ULayout(67),
// ULayout(32776), ULayout(0)]; against 0.2.11 it passes. In poolshark,
// `a_zero_sized_parameter_takes_its_slot` covers the encoding.
#[cfg(feature = "pool")]
unsafe impl<K: Ord + Clone, V: Clone, const SIZE: usize> IsoPoolable
    for Node<K, V, SIZE>
{
    const DISCRIMINANT: Option<Discriminant> =
        Discriminant::new_p2_size::<K, V, SIZE>(location_id!());
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Drop for Node<K, V, SIZE> {
    fn drop(&mut self) {
        // Re-entrancy guard: see MAX_DROP_DEPTH. Past the limit, move
        // this node to the deferred queue and return — the field is
        // ManuallyDrop, so no glue runs and ownership transfers to the
        // queue; the outermost frame below destroys it iteratively
        // (via its DepthGuard, so the drain also runs when unwinding).
        // DROP_DEPTH is const-init with no drop glue and normally
        // survives thread teardown; only if it is inaccessible
        // (platforms without native TLS) degrade to the plain
        // recursive drop.
        let cell = DROP_DEPTH
            .try_with(|d| (d.get(), d as *const Cell<usize> as usize))
            .ok();
        let Some((depth, tag)) = cell else {
            return self.really_drop();
        };
        if depth >= MAX_DROP_DEPTH {
            let b = Box::new(unsafe { ptr::read(self) });
            let raw = Box::into_raw(b) as *mut ();
            deferred_lock().entry(tag).or_default().push(Deferred(
                drop_deferred_node::<K, V, SIZE> as unsafe fn(*mut ()),
                raw,
            ));
            DROP_DEFERRED_LEN.fetch_add(1, AOrdering::Relaxed);
            return;
        }
        let _guard = DepthGuard { depth, tag };
        let _ = DROP_DEPTH.try_with(|d| d.set(depth + 1));
        self.really_drop()
    }
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Node<K, V, SIZE> {
    /// The unguarded destructor body; only called from `drop`, under
    /// the DepthGuard whenever the TLS is accessible.
    // XCR claude for claude: [bug/high] With `pool`, a node can be freed without
    // dropping its chunk or its `min_key` and `max_key`, so the entries of that
    // chunk are never dropped. `NodeInner` keeps those three in `MaybeUninit` and has
    // no `Drop`; only `NodeInner::reset` drops them, and `really_drop` calls it only
    // when `Arc::get_mut` succeeds. When `get_mut` fails and this still turns out to
    // be the last strong reference, `Arc` frees the node and drops only `left` and
    // `right`. That happens when
    // - a `WeakMapRef` or `WeakSetRef` is alive, because `get_mut` wants no weak
    //   references. `let w = m.downgrade(); drop(m);` on a `Map<u32, Canary, 8>` of
    //   100 entries, `Canary` counting its clones and drops, leaves 8 of them live
    //   for good, also after `drop(w)`. `Node::make_mut` goes the same way: one
    //   `insert_cow` on a map that only a weak reference shares leaks 8.
    // - two threads drop the last two clones of a map at once: both see a count of
    //   2 and take the `None` arm, and the second frees the node. Two threads
    //   dropping the two clones of a 4-entry map off a barrier leaked in 3 of
    //   200,000 rounds.
    // Without `pool` neither leaks. No test holds a weak reference across a drop or
    // counts drops across threads. Fix: give the pooled `NodeInner` a `Drop` that
    // does what `reset` does, so whichever reference is last drops the three
    // fields; `reset` leaves `height_and_size` at 0, which makes that `Drop` do
    // nothing for a node that went through it. (pool-drop-01)
    // 2026-12-02 claude: Fixed: the pooled NodeInner has a Drop that calls reset, so
    // whichever reference is last drops the chunk and the two keys; reset leaves
    // height_and_size at 0, so a node that went through it is not dropped twice.
    // Regression: tests::contract::a_weak_reference_keeps_no_value_alive with
    // --features pool (a drop counter; drop a map under a WeakMapRef, and insert_cow
    // under one) fails without the Drop. The two-thread race has no deterministic
    // test; the scratch race (two threads dropping the two clones off a barrier)
    // leaked in 3 of 200,000 rounds before and takes the same path the weak test
    // does.
    fn really_drop(&mut self) {
        // an ordinary local: if `reset` unwinds, this drops what it did not reach
        let mut arc = unsafe { ManuallyDrop::take(&mut self.0) };
        if let Some(inner) = Arc::get_mut(&mut arc) {
            unsafe { inner.reset() }
            if let Some(mut n) = unsafe { insert_raw(Self(ManuallyDrop::new(arc))) } {
                unsafe { ManuallyDrop::drop(&mut n.0) };
                mem::forget(n); // don't call ourselves recursively
            }
        }
    }
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Clone for Node<K, V, SIZE> {
    fn clone(&self) -> Self {
        Self(ManuallyDrop::new(Arc::clone(&*self.0)))
    }
}

#[cfg(not(feature = "pool"))]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Clone for Node<K, V, SIZE> {
    fn clone(&self) -> Self {
        Self(Arc::clone(&self.0))
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Deref for Node<K, V, SIZE> {
    type Target = NodeInner<K, V, SIZE>;

    fn deref(&self) -> &Self::Target {
        &*self.0
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Node<K, V, SIZE> {
    fn downgrade(&self) -> WeakNode<K, V, SIZE> {
        WeakNode(Arc::downgrade(&self.0))
    }

    #[cfg(feature = "pool")]
    fn make_mut<'a>(&'a mut self) -> &'a mut NodeInner<K, V, SIZE> {
        match Arc::get_mut(&mut *self.0).map(|n| n as *mut _) {
            Some(t) => unsafe { &mut *t },
            None => {
                let mut n = take::<Node<K, V, SIZE>>();
                *Arc::get_mut(&mut *n.0).unwrap() = (**self.0).clone();
                *self = n;
                Arc::get_mut(&mut *self.0).unwrap()
            }
        }
    }

    #[cfg(not(feature = "pool"))]
    fn make_mut(&mut self) -> &mut NodeInner<K, V, SIZE> {
        Arc::make_mut(&mut self.0)
    }

    // The pointer is the `Arc`'s own, not one made from the reference `make_mut`
    // returns, so a later `make_mut` of this node leaves it valid.
    fn make_mut_ptr(&mut self) -> NodeMut<K, V, SIZE> {
        self.make_mut();
        NodeMut(unsafe { NonNull::new_unchecked(Arc::as_ptr(self.arc()) as *mut _) })
    }

    #[cfg(feature = "pool")]
    fn arc(&self) -> &Arc<NodeInner<K, V, SIZE>> {
        &self.0
    }

    #[cfg(not(feature = "pool"))]
    fn arc(&self) -> &Arc<NodeInner<K, V, SIZE>> {
        &self.0
    }
}

#[derive(Clone)]
pub(crate) struct WeakNode<K: Ord + Clone, V: Clone, const SIZE: usize>(
    Weak<NodeInner<K, V, SIZE>>,
);

impl<K: Ord + Clone, V: Clone, const SIZE: usize> WeakNode<K, V, SIZE> {
    fn upgrade(&self) -> Option<Node<K, V, SIZE>> {
        #[cfg(feature = "pool")]
        {
            Weak::upgrade(&self.0).map(|n| Node(ManuallyDrop::new(n)))
        }
        #[cfg(not(feature = "pool"))]
        {
            Weak::upgrade(&self.0).map(Node)
        }
    }
}

impl<K, V, const SIZE: usize> NodeInner<K, V, SIZE>
where
    K: Ord + Clone,
    V: Clone,
{
    #[cfg(feature = "pool")]
    unsafe fn reset(&mut self) {
        if self.height_and_size > 0 {
            // Not live from here on, so a drop that panics below leaves nothing
            // to drop twice; what it leaves undropped is still in the node.
            self.height_and_size = 0;
            unsafe { self.live.assume_init_drop() }
            self.left = Tree::Empty;
            self.right = Tree::Empty;
        }
    }

    // a node that is not in the pool is live
    #[cfg(feature = "pool")]
    fn live(&self) -> &Live<K, V, SIZE> {
        unsafe { self.live.assume_init_ref() }
    }

    #[cfg(feature = "pool")]
    fn live_mut(&mut self) -> &mut Live<K, V, SIZE> {
        unsafe { self.live.assume_init_mut() }
    }

    #[cfg(feature = "pool")]
    fn elts(&self) -> &Chunk<K, V, SIZE> {
        &self.live().elts
    }

    #[cfg(not(feature = "pool"))]
    fn elts(&self) -> &Chunk<K, V, SIZE> {
        &self.elts
    }

    #[cfg(feature = "pool")]
    fn elts_mut(&mut self) -> &mut Chunk<K, V, SIZE> {
        &mut self.live_mut().elts
    }

    #[cfg(not(feature = "pool"))]
    fn elts_mut(&mut self) -> &mut Chunk<K, V, SIZE> {
        &mut self.elts
    }

    #[cfg(feature = "pool")]
    fn min_key(&self) -> &K {
        &self.live().min_key
    }

    #[cfg(not(feature = "pool"))]
    fn min_key(&self) -> &K {
        &self.min_key
    }

    #[cfg(feature = "pool")]
    fn max_key(&self) -> &K {
        &self.live().max_key
    }

    #[cfg(not(feature = "pool"))]
    fn max_key(&self) -> &K {
        &self.max_key
    }

    fn height(&self) -> u8 {
        (self.height_and_size >> 56) as u8
    }

    #[cfg(feature = "pool")]
    fn mutated(&mut self) {
        let live = self.live_mut();
        if let Some((min, max)) = live.elts.min_max_key() {
            live.min_key = min;
            live.max_key = max;
        }
        self.height_and_size = pack_height_and_size(
            1 + max(self.left.height(), self.right.height()),
            self.left.len() + self.right.len(),
        );
    }

    #[cfg(not(feature = "pool"))]
    fn mutated(&mut self) {
        if let Some((min, max)) = self.elts().min_max_key() {
            self.min_key = min;
            self.max_key = max;
        }
        self.height_and_size = pack_height_and_size(
            1 + max(self.left.height(), self.right.height()),
            self.left.len() + self.right.len(),
        );
    }
}

#[derive(Clone)]
pub(crate) enum WeakTree<K: Ord + Clone, V: Clone, const SIZE: usize> {
    Empty,
    Node(WeakNode<K, V, SIZE>),
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> WeakTree<K, V, SIZE> {
    pub(crate) fn upgrade(&self) -> Option<Tree<K, V, SIZE>> {
        match self {
            WeakTree::Empty => Some(Tree::Empty),
            WeakTree::Node(n) => n.upgrade().map(Tree::Node),
        }
    }
}

#[derive(Clone)]
pub(crate) enum Tree<K: Ord + Clone, V: Clone, const SIZE: usize> {
    Empty,
    Node(Node<K, V, SIZE>),
}

impl<K, V, const SIZE: usize> Hash for Tree<K, V, SIZE>
where
    K: Hash + Ord + Clone,
    V: Hash + Clone,
{
    fn hash<H: Hasher>(&self, state: &mut H) {
        for elt in self {
            elt.hash(state)
        }
    }
}

impl<K, V, const SIZE: usize> Default for Tree<K, V, SIZE>
where
    K: Ord + Clone,
    V: Clone,
{
    fn default() -> Tree<K, V, SIZE> {
        Tree::Empty
    }
}

impl<K, V, const SIZE: usize> PartialEq for Tree<K, V, SIZE>
where
    K: PartialEq + Ord + Clone,
    V: PartialEq + Clone,
{
    fn eq(&self, other: &Tree<K, V, SIZE>) -> bool {
        self.len() == other.len() && self.into_iter().zip(other).all(|(e0, e1)| e0 == e1)
    }
}

impl<K, V, const SIZE: usize> Eq for Tree<K, V, SIZE>
where
    K: Eq + Ord + Clone,
    V: Eq + Clone,
{
}

impl<K, V, const SIZE: usize> PartialOrd for Tree<K, V, SIZE>
where
    K: Ord + Clone,
    V: PartialOrd + Clone,
{
    fn partial_cmp(&self, other: &Tree<K, V, SIZE>) -> Option<Ordering> {
        self.into_iter().partial_cmp(other.into_iter())
    }
}

impl<K, V, const SIZE: usize> Ord for Tree<K, V, SIZE>
where
    K: Ord + Clone,
    V: Ord + Clone,
{
    fn cmp(&self, other: &Tree<K, V, SIZE>) -> Ordering {
        self.into_iter().cmp(other.into_iter())
    }
}

impl<K, V, const SIZE: usize> Debug for Tree<K, V, SIZE>
where
    K: Debug + Ord + Clone,
    V: Debug + Clone,
{
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.debug_map().entries(self.into_iter()).finish()
    }
}

impl<'a, Q, K, V, const SIZE: usize> Index<&'a Q> for Tree<K, V, SIZE>
where
    Q: Ord,
    K: Ord + Clone + Borrow<Q>,
    V: Clone,
{
    type Output = V;
    fn index(&self, k: &Q) -> &V {
        self.get(k).expect("element not found for key")
    }
}

type ChunkIter<'a, K, V> = iter::Zip<slice::Iter<'a, K>, slice::Iter<'a, V>>;
type ChunkIterMut<'a, K, V> = iter::Zip<slice::Iter<'a, K>, slice::IterMut<'a, V>>;

#[derive(Clone, Copy)]
enum Side {
    Left,
    Right,
}

impl Side {
    fn opposite(self) -> Self {
        match self {
            Side::Left => Side::Right,
            Side::Right => Side::Left,
        }
    }

    fn take<I: DoubleEndedIterator>(self, elts: &mut I) -> Option<I::Item> {
        match self {
            Side::Left => elts.next(),
            Side::Right => elts.next_back(),
        }
    }
}

// A node as a walk of `'a` holds it: `&Node` to read the tree, `NodeMut` to copy it
// on write
trait Held<'a>: Copy {
    type Key;
    type Elts: DoubleEndedIterator;

    fn is(self, other: Self) -> bool;
    fn min_key(&self) -> &Self::Key;
    fn max_key(&self) -> &Self::Key;
    fn keys(&self) -> &[Self::Key];
    fn child(self, side: Side) -> Option<Self>;
    fn open(self, elts: Range<usize>) -> Self::Elts;
}

impl<'a, K: Ord + Clone, V: Clone, const SIZE: usize> Held<'a> for &'a Node<K, V, SIZE> {
    type Key = K;
    type Elts = ChunkIter<'a, K, V>;

    fn is(self, other: Self) -> bool {
        ptr::eq(self, other)
    }

    fn min_key(&self) -> &K {
        NodeInner::min_key(self)
    }

    fn max_key(&self) -> &K {
        NodeInner::max_key(self)
    }

    fn keys(&self) -> &[K] {
        self.elts().keys()
    }

    fn child(self, side: Side) -> Option<Self> {
        let child = match side {
            Side::Left => &self.left,
            Side::Right => &self.right,
        };
        match child {
            Tree::Empty => None,
            Tree::Node(child) => Some(child),
        }
    }

    fn open(self, elts: Range<usize>) -> Self::Elts {
        self.elts().range(elts)
    }
}

// A node that only the `IterMut` walking it can reach. The two ends of the walk hold
// the same nodes, and the caller holds `&mut V`s into every node an end has opened, so
// - the pointer is the node's `Arc`'s own (`Node::make_mut_ptr`), and a reference
//   made from it is gone before either end makes another
// - `open` is called once for a node, and `keys` only before it
// It has no lifetime of its own: an `IterMut` keeps these in an `ArrayVec`, which has
// a destructor, and one would hold the map borrowed until the `IterMut` was dropped.
struct NodeMut<K: Ord + Clone, V: Clone, const SIZE: usize>(
    NonNull<NodeInner<K, V, SIZE>>,
);

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Clone for NodeMut<K, V, SIZE> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Copy for NodeMut<K, V, SIZE> {}

impl<'a, K, V, const SIZE: usize> Held<'a> for NodeMut<K, V, SIZE>
where
    K: 'a + Ord + Clone,
    V: 'a + Clone,
{
    type Key = K;
    type Elts = ChunkIterMut<'a, K, V>;

    fn is(self, other: Self) -> bool {
        self.0 == other.0
    }

    fn min_key(&self) -> &K {
        unsafe { self.0.as_ref() }.min_key()
    }

    fn max_key(&self) -> &K {
        unsafe { self.0.as_ref() }.max_key()
    }

    fn keys(&self) -> &[K] {
        unsafe { self.0.as_ref() }.elts().keys()
    }

    fn child(self, side: Side) -> Option<Self> {
        let node = unsafe { &mut *self.0.as_ptr() };
        let child = match side {
            Side::Left => &mut node.left,
            Side::Right => &mut node.right,
        };
        match child {
            Tree::Empty => None,
            Tree::Node(child) => Some(child.make_mut_ptr()),
        }
    }

    fn open(self, elts: Range<usize>) -> Self::Elts {
        unsafe { &mut *self.0.as_ptr() }
            .elts_mut()
            .range_mut_cow(elts)
    }
}

struct Cursor<N, E> {
    stack: ArrayVec<(bool, N), MAX_DEPTH>,
    // the node this end opened last, and what is left of its elements
    elts: Option<(N, E)>,
}

enum Ends<N, E> {
    Apart {
        front: Cursor<N, E>,
        back: Cursor<N, E>,
    },
    // both ends are in one node, and what is left of its elements is all that is left
    Met(E),
}

struct Walk<N, E, R, Q: ?Sized> {
    q: PhantomData<Q>,
    bounds: R,
    ends: Ends<N, E>,
}

impl<'a, N, R, Q> Walk<N, N::Elts, R, Q>
where
    N: Held<'a>,
    N::Key: Borrow<Q>,
    Q: Ord + ?Sized,
    R: RangeBounds<Q>,
{
    fn new(root: Option<N>, bounds: R) -> Self {
        let stack: ArrayVec<_, MAX_DEPTH> =
            root.into_iter().map(|root| (false, root)).collect();
        Walk {
            q: PhantomData,
            bounds,
            ends: Ends::Apart {
                front: Cursor {
                    stack: stack.clone(),
                    elts: None,
                },
                back: Cursor { stack, elts: None },
            },
        }
    }

    fn within(bounds: &R, side: Side, k: &N::Key) -> bool {
        match side {
            Side::Left => match bounds.start_bound() {
                Bound::Unbounded => true,
                Bound::Included(bound) => k.borrow() >= bound,
                Bound::Excluded(bound) => k.borrow() > bound,
            },
            Side::Right => match bounds.end_bound() {
                Bound::Unbounded => true,
                Bound::Included(bound) => k.borrow() <= bound,
                Bound::Excluded(bound) => k.borrow() < bound,
            },
        }
    }

    // can a key past `k` on this side be inside the bound on that side
    fn reaches_past(bounds: &R, side: Side, k: &N::Key) -> bool {
        match side {
            Side::Left => match bounds.start_bound() {
                Bound::Unbounded => true,
                Bound::Included(bound) | Bound::Excluded(bound) => k.borrow() > bound,
            },
            Side::Right => match bounds.end_bound() {
                Bound::Unbounded => true,
                Bound::Included(bound) | Bound::Excluded(bound) => k.borrow() < bound,
            },
        }
    }

    fn push_child(
        bounds: &R,
        stack: &mut ArrayVec<(bool, N), MAX_DEPTH>,
        node: N,
        side: Side,
    ) {
        let key = match side {
            Side::Left => node.min_key(),
            Side::Right => node.max_key(),
        };
        if Self::reaches_past(bounds, side, key) {
            if let Some(child) = node.child(side) {
                stack.push((false, child))
            }
        }
    }

    fn trim(bounds: &R, node: &N) -> Range<usize> {
        let keys = node.keys();
        let start = if Self::within(bounds, Side::Left, node.min_key()) {
            0
        } else {
            keys.partition_point(|k| !Self::within(bounds, Side::Left, k))
        };
        let end = if Self::within(bounds, Side::Right, node.max_key()) {
            keys.len()
        } else {
            keys.partition_point(|k| Self::within(bounds, Side::Right, k))
        };
        start..end.max(start)
    }

    #[inline(always)]
    fn step(&mut self, near: Side) -> Option<<N::Elts as Iterator>::Item> {
        let Self { bounds, ends, .. } = self;
        loop {
            let (me, other) = match ends {
                Ends::Met(elts) => return near.take(elts),
                Ends::Apart { front, back } => match near {
                    Side::Left => (front, back),
                    Side::Right => (back, front),
                },
            };
            if let Some((_, elts)) = &mut me.elts {
                if let Some(elt) = near.take(elts) {
                    return Some(elt);
                }
            }
            let node = loop {
                let (visited, node) = me.stack.last_mut()?;
                let node = *node;
                if !*visited {
                    *visited = true;
                    Self::push_child(bounds, &mut me.stack, node, near);
                    continue;
                }
                me.stack.pop();
                Self::push_child(bounds, &mut me.stack, node, near.opposite());
                if Self::within(bounds, Side::Left, node.max_key())
                    && Self::within(bounds, Side::Right, node.min_key())
                {
                    break node;
                }
            };
            match other.elts.take() {
                Some((at, elts)) if at.is(node) => *ends = Ends::Met(elts),
                elts => {
                    other.elts = elts;
                    me.elts = Some((node, node.open(Self::trim(bounds, &node))));
                }
            }
        }
    }
}

pub struct Iter<'a, R, Q, K, V, const SIZE: usize>(
    Walk<&'a Node<K, V, SIZE>, ChunkIter<'a, K, V>, R, Q>,
)
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone;

impl<'a, R, Q, K, V, const SIZE: usize> Iterator for Iter<'a, R, Q, K, V, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
{
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        self.0.step(Side::Left)
    }
}

impl<'a, R, Q, K, V, const SIZE: usize> DoubleEndedIterator for Iter<'a, R, Q, K, V, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
{
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.step(Side::Right)
    }
}

pub struct IterMut<'a, R, Q, K, V, const SIZE: usize>(
    Walk<NodeMut<K, V, SIZE>, ChunkIterMut<'a, K, V>, R, Q>,
    PhantomData<&'a mut Tree<K, V, SIZE>>,
)
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone;

impl<'a, R, Q, K, V, const SIZE: usize> Iterator for IterMut<'a, R, Q, K, V, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
{
    type Item = (&'a K, &'a mut V);
    fn next(&mut self) -> Option<Self::Item> {
        self.0.step(Side::Left)
    }
}

impl<'a, R, Q, K, V, const SIZE: usize> DoubleEndedIterator
    for IterMut<'a, R, Q, K, V, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
{
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.step(Side::Right)
    }
}

impl<'a, K, V, const SIZE: usize> IntoIterator for &'a Tree<K, V, SIZE>
where
    K: 'a + Ord + Clone,
    V: 'a + Clone,
{
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, RangeFull, K, K, V, SIZE>;
    fn into_iter(self) -> Self::IntoIter {
        self.range(..)
    }
}

impl<K, V, const SIZE: usize> Tree<K, V, SIZE>
where
    K: Ord + Clone,
    V: Clone,
{
    pub(crate) fn new() -> Self {
        Tree::Empty
    }

    pub(crate) fn downgrade(&self) -> WeakTree<K, V, SIZE> {
        match self {
            Tree::Empty => WeakTree::Empty,
            Tree::Node(n) => WeakTree::Node(n.downgrade()),
        }
    }

    pub(crate) fn strong_count(&self) -> usize {
        match self {
            Tree::Empty => 0,
            Tree::Node(n) => Arc::strong_count(&n.0),
        }
    }

    pub(crate) fn weak_count(&self) -> usize {
        match self {
            Tree::Empty => 0,
            Tree::Node(n) => Arc::weak_count(&n.0),
        }
    }

    pub(crate) fn range<'a, Q, R>(&'a self, r: R) -> Iter<'a, R, Q, K, V, SIZE>
    where
        Q: Ord + ?Sized + 'a,
        K: Borrow<Q>,
        R: RangeBounds<Q> + 'a,
    {
        let root = match self {
            Tree::Empty => None,
            Tree::Node(n) => Some(n),
        };
        Iter(Walk::new(root, r))
    }

    pub(crate) fn range_mut_cow<'a, Q, R>(
        &'a mut self,
        r: R,
    ) -> IterMut<'a, R, Q, K, V, SIZE>
    where
        Q: Ord + ?Sized + 'a,
        K: Borrow<Q>,
        R: RangeBounds<Q> + 'a,
    {
        let root = match self {
            Tree::Empty => None,
            Tree::Node(n) => Some(n.make_mut_ptr()),
        };
        IterMut(Walk::new(root, r), PhantomData)
    }

    pub(crate) fn iter_mut_cow<'a, Q>(
        &'a mut self,
    ) -> IterMut<'a, RangeFull, Q, K, V, SIZE>
    where
        Q: Ord + ?Sized + 'a,
        K: Borrow<Q>,
    {
        self.range_mut_cow(..)
    }

    // This is the same as create except it makes no assumption about the tree
    // heights or tree balance, so you can pass it anything, and it will return
    // a balanced tree.
    fn join(l: &Tree<K, V, SIZE>, elts: Chunk<K, V, SIZE>, r: &Tree<K, V, SIZE>) -> Self {
        match (l, r) {
            (Tree::Node(ln), _) if ln.height() > r.height().saturating_add(3) => {
                Tree::rotate(&ln.left, ln.elts().clone(), &Tree::join(&ln.right, elts, r))
            }
            (_, Tree::Node(rn)) if rn.height() > l.height().saturating_add(3) => {
                Tree::rotate(&Tree::join(l, elts, &rn.left), rn.elts().clone(), &rn.right)
            }
            (_, _) => Tree::rotate(l, elts, r),
        }
    }

    /// split the tree according to elts, return two balanced trees
    /// representing all the elements less than and greater than elts,
    /// if there is a possible intersection return the intersecting
    /// chunk. In the case of an intersection there may also be an
    /// intersection at the left and/or right nodes.
    fn split(&self, vmin: &K, vmax: &K) -> (Self, Option<Chunk<K, V, SIZE>>, Self) {
        match self {
            Tree::Empty => (Tree::Empty, None, Tree::Empty),
            Tree::Node(ref n) => {
                if vmax < n.min_key() {
                    let (ll, inter, rl) = n.left.split(vmin, vmax);
                    (ll, inter, Tree::join(&rl, n.elts().clone(), &n.right))
                } else if vmin > n.max_key() {
                    let (lr, inter, rr) = n.right.split(vmin, vmax);
                    (Tree::join(&n.left, n.elts().clone(), &lr), inter, rr)
                } else {
                    (n.left.clone(), Some(n.elts().clone()), n.right.clone())
                }
            }
        }
    }

    /// merge all the values in the root node of from into to, and
    /// return from with it's current root remove, and to with the
    /// elements merged. f is passed from's value, then to's.
    fn merge_root_to<F>(
        from: &Tree<K, V, SIZE>,
        to: &Tree<K, V, SIZE>,
        f: &mut F,
    ) -> (Self, Self)
    where
        F: FnMut(&K, &V, &V) -> Option<V>,
    {
        match (from, to) {
            (Tree::Empty, to) => (Tree::Empty, to.clone()),
            (Tree::Node(ref n), to) => {
                let to =
                    to.update_chunk(n.elts().to_vec(), &mut |k0, v0, cur| match cur {
                        None => Some((k0, v0)),
                        Some((_, v1)) => f(&k0, &v0, v1).map(|v| (k0, v)),
                    });
                if n.height() == 1 {
                    (Tree::Empty, to)
                } else {
                    match n.right {
                        Tree::Empty => (n.left.clone(), to),
                        Tree::Node(_) => {
                            let elts = n.right.min_elts().unwrap();
                            let right = n.right.remove_min_elts();
                            (Tree::join(&n.left, elts.clone(), &right), to)
                        }
                    }
                }
            }
        }
    }

    /// merge two trees, where f is run on the intersection. O(log(n)
    /// + m) where n is the size of the largest tree, and m is the number of
    /// intersecting chunks.
    // XCR claude for claude: [bug/high] `union`, `intersect` and `diff` hand the two
    // values to `f` in an order that depends on the shape of the trees, so an `f`
    // that is not symmetric gives wrong values. The docs of `Map::union` name them
    // `v0` and `v1`, `v0` from `self`. Three places swap them:
    // - `Tree::union`: when `t0` is not the taller tree it calls
    //   `merge_root_to(&t1, &t0, f)`, and `merge_root_to` calls
    //   `f(k, from's value, to's value)`, so `f` gets `t1`'s value first.
    // - `Tree::intersect_int`: its last arm recurses as `intersect_int(&tl, &n0.left)`
    //   and `intersect_int(&r1, &tr)`, the part of `t1` first.
    // - `Chunk::intersect`: it swaps `c0` and `c1` to search for the shorter in the
    //   longer, then calls `f(k, shorter's value, longer's value)`.
    // Repro with 8-entry chunks, every value of `a` being "a" and of `b` "b":
    //     a.union(&b, |_, v0, _| Some(*v0))
    // and the same `f` for `intersect` and `diff`. With keys 0..6 in both, all three
    // results hold "b" for every key. With 0..1000 in both, `union` holds "b" for 840
    // keys, `intersect` and `diff` for all 1000. With `a` 0..1000 and `b` 0..10,
    // `union` holds "b" for all 10 shared keys and the other two for 2. The rayon
    // `FromParallelIterator` of `Map` reduces with
    // `m0.union(&m1, |_, _, v1| Some(v1.clone()))`, so which duplicate it keeps is
    // arbitrary too. Sets are not affected: their values are `()`. The tests pass
    // because their `f` is `v0 + v1` or ignores the values. Fix: keep the part of
    // `t0` first in every call (the two recursive calls of `intersect_int` compute
    // the same thing with their arguments the other way round), and tell
    // `merge_root_to` and `Chunk::intersect` which side is `t0`'s. (setop-order-01)
    // 2026-12-02 claude: Fixed: Tree::union swaps the callback's values back when it
    // merges t1's root into t0, Tree::intersect_int walks t0's part first, and
    // Chunk::intersect indexes c0 and c1 by which is which and not by which is
    // shorter. Map::union, intersect and diff now document (key, value in self, value
    // in other). The rayon FromParallelIterator reduce relied on that order and is now
    // later-wins as it says. Regression:
    // tests::contract::set_operations_pass_the_value_of_self_first (self's values all
    // 0, other's all 1, over six shapes of two maps; the callback asserts which is
    // which and the results are checked against a BTreeMap).
    pub(crate) fn union<F>(
        t0: &Tree<K, V, SIZE>,
        t1: &Tree<K, V, SIZE>,
        f: &mut F,
    ) -> Self
    where
        F: FnMut(&K, &V, &V) -> Option<V>,
    {
        match (t0, t1) {
            (Tree::Empty, Tree::Empty) => Tree::Empty,
            (Tree::Empty, t1) => t1.clone(),
            (t0, Tree::Empty) => t0.clone(),
            (Tree::Node(ref n0), Tree::Node(ref n1)) => {
                if n0.height() > n1.height() {
                    match t1.split(n0.min_key(), n0.max_key()) {
                        (_, Some(_), _) => {
                            let (t0, t1) = Tree::merge_root_to(&t0, &t1, f);
                            Tree::union(&t0, &t1, f)
                        }
                        (l1, None, r1) => Tree::join(
                            &Tree::union(&n0.left, &l1, f),
                            n0.elts().clone(),
                            &Tree::union(&n0.right, &r1, f),
                        ),
                    }
                } else {
                    match t0.split(n1.min_key(), n1.max_key()) {
                        (_, Some(_), _) => {
                            let (t1, t0) =
                                Tree::merge_root_to(&t1, &t0, &mut |k, v1, v0| {
                                    f(k, v0, v1)
                                });
                            Tree::union(&t0, &t1, f)
                        }
                        (l0, None, r0) => Tree::join(
                            &Tree::union(&l0, &n1.left, f),
                            n1.elts().clone(),
                            &Tree::union(&r0, &n1.right, f),
                        ),
                    }
                }
            }
        }
    }

    fn intersect_int<F>(
        t0: &Tree<K, V, SIZE>,
        t1: &Tree<K, V, SIZE>,
        r: &mut Vec<(K, V)>,
        f: &mut F,
    ) where
        F: FnMut(&K, &V, &V) -> Option<V>,
    {
        match (t0, t1) {
            (Tree::Empty, _) => (),
            (_, Tree::Empty) => (),
            (Tree::Node(ref n0), t1) => match t1.split(n0.min_key(), n0.max_key()) {
                (l1, None, r1) => {
                    Tree::intersect_int(&n0.left, &l1, r, f);
                    Tree::intersect_int(&n0.right, &r1, r, f);
                }
                (l1, Some(elts), r1) if elts.len() == 0 => {
                    Tree::intersect_int(&n0.left, &l1, r, f);
                    Tree::intersect_int(&n0.right, &r1, r, f);
                }
                (l1, Some(elts), r1) => {
                    let (min_k, max_k) = elts.min_max_key().unwrap();
                    Chunk::intersect(n0.elts(), &elts, r, f);
                    if n0.min_key() < &min_k && n0.max_key() > &max_k {
                        Tree::intersect_int(t0, &Tree::concat(&l1, &r1), r, f)
                    } else if n0.min_key() >= &min_k && n0.max_key() <= &max_k {
                        let t0 = Tree::concat(&n0.left, &n0.right);
                        let t1 = Tree::join(&l1, elts, &r1);
                        Tree::intersect_int(&t0, &t1, r, f);
                    } else if n0.min_key() < &min_k {
                        let tl = Tree::join(&n0.left, n0.elts().clone(), &Tree::Empty);
                        Tree::intersect_int(&tl, &l1, r, f);
                        let tr = Tree::join(&Tree::Empty, elts, &r1);
                        Tree::intersect_int(&n0.right, &tr, r, f);
                    } else {
                        let tl = Tree::join(&l1, elts, &Tree::Empty);
                        Tree::intersect_int(&n0.left, &tl, r, f);
                        let tr = Tree::join(&Tree::Empty, n0.elts().clone(), &n0.right);
                        Tree::intersect_int(&tr, &r1, r, f);
                    }
                }
            },
        }
    }

    pub(crate) fn intersect<F>(
        t0: &Tree<K, V, SIZE>,
        t1: &Tree<K, V, SIZE>,
        f: &mut F,
    ) -> Self
    where
        F: FnMut(&K, &V, &V) -> Option<V>,
    {
        let mut r = Vec::new();
        Tree::intersect_int(t0, t1, &mut r, f);
        Tree::Empty.insert_many(r.into_iter())
    }

    pub(crate) fn diff<F>(t0: &Tree<K, V, SIZE>, t1: &Tree<K, V, SIZE>, f: &mut F) -> Self
    where
        F: FnMut(&K, &V, &V) -> Option<V>,
    {
        let mut actions = Vec::new();
        Tree::intersect_int(t0, t1, &mut Vec::new(), &mut |k, v0, v1| {
            actions.push((k.clone(), f(k, v0, v1)));
            None
        });
        t0.update_many(actions, &mut |k, v, _| v.map(|v| (k, v)))
    }

    pub(crate) fn len(&self) -> usize {
        match self {
            Tree::Empty => 0,
            Tree::Node(n) => {
                // on a 64 bit platform usize == u64, and on a 32 bit
                // platform there can't be enough elements to overflow
                // a u32
                let size_of_children = (n.height_and_size & 0x00ffffff_ffffffff) as usize;
                n.elts().len() + size_of_children
            }
        }
    }

    fn height(&self) -> u8 {
        match self {
            Tree::Empty => 0,
            Tree::Node(ref n) => n.height(),
        }
    }

    #[cfg(feature = "pool")]
    fn create(
        l: &Tree<K, V, SIZE>,
        elts: Chunk<K, V, SIZE>,
        r: &Tree<K, V, SIZE>,
    ) -> Self {
        let (min_key, max_key) = elts.min_max_key().unwrap();
        let height_and_size =
            pack_height_and_size(1 + max(l.height(), r.height()), l.len() + r.len());
        let mut t = take::<Node<K, V, SIZE>>();
        let inner = Arc::get_mut(&mut t.0).unwrap();
        inner.live = MaybeUninit::new(Live {
            elts,
            min_key,
            max_key,
        });
        inner.left = l.clone();
        inner.right = r.clone();
        inner.height_and_size = height_and_size;
        Tree::Node(t)
    }

    #[cfg(not(feature = "pool"))]
    fn create(
        l: &Tree<K, V, SIZE>,
        elts: Chunk<K, V, SIZE>,
        r: &Tree<K, V, SIZE>,
    ) -> Self {
        let (min_key, max_key) = elts.min_max_key().unwrap();
        let height_and_size =
            pack_height_and_size(1 + max(l.height(), r.height()), l.len() + r.len());
        let n = NodeInner {
            elts,
            min_key,
            max_key,
            left: l.clone(),
            right: r.clone(),
            height_and_size,
        };
        Tree::Node(Node(Arc::new(n)))
    }

    fn in_bal(l: &Tree<K, V, SIZE>, r: &Tree<K, V, SIZE>) -> bool {
        let (hl, hr) = (l.height(), r.height());
        (hl <= hr.saturating_add(2)) && (hr <= hl.saturating_add(2))
    }

    fn compact(self) -> Self {
        match self {
            Tree::Empty => self,
            Tree::Node(ref tn) => {
                let len = tn.elts().len();
                if len > SIZE >> 1 {
                    self
                } else {
                    match tn.right.min_elts() {
                        None => self,
                        Some(chunk) => {
                            let n = SIZE - len;
                            let to_add =
                                chunk.into_iter().map(|(k, v)| (k.clone(), v.clone()));
                            let overflow = chunk
                                .into_iter()
                                .skip(n)
                                .map(|(k, v)| (k.clone(), v.clone()));
                            let elts = tn.elts().append(to_add);
                            let t =
                                Tree::bal(&tn.left, elts, &tn.right.remove_min_elts());
                            if n >= chunk.len() {
                                t
                            } else {
                                t.insert_many(overflow)
                            }
                        }
                    }
                }
            }
        }
    }

    // `l` and `r` are balanced and their heights are within 3 of each other
    fn rotate(
        l: &Tree<K, V, SIZE>,
        elts: Chunk<K, V, SIZE>,
        r: &Tree<K, V, SIZE>,
    ) -> Self {
        let (hl, hr) = (l.height(), r.height());
        debug_assert!(hl <= hr.saturating_add(3) && hr <= hl.saturating_add(3));
        if hl > hr.saturating_add(2) {
            match *l {
                Tree::Empty => panic!("tree heights wrong"),
                Tree::Node(ref ln) => {
                    if ln.left.height() >= ln.right.height() {
                        Tree::create(
                            &ln.left,
                            ln.elts().clone(),
                            &Tree::create(&ln.right, elts, r),
                        )
                    } else {
                        match ln.right {
                            Tree::Empty => panic!("tree heights wrong"),
                            Tree::Node(ref lrn) => Tree::create(
                                &Tree::create(&ln.left, ln.elts().clone(), &lrn.left),
                                lrn.elts().clone(),
                                &Tree::create(&lrn.right, elts, r),
                            ),
                        }
                    }
                }
            }
        } else if hr > hl.saturating_add(2) {
            match *r {
                Tree::Empty => panic!("tree heights are wrong"),
                Tree::Node(ref rn) => {
                    if rn.right.height() >= rn.left.height() {
                        Tree::create(
                            &Tree::create(l, elts, &rn.left),
                            rn.elts().clone(),
                            &rn.right,
                        )
                    } else {
                        match rn.left {
                            Tree::Empty => panic!("tree heights are wrong"),
                            Tree::Node(ref rln) => Tree::create(
                                &Tree::create(l, elts, &rln.left),
                                rln.elts().clone(),
                                &Tree::create(&rln.right, rn.elts().clone(), &rn.right),
                            ),
                        }
                    }
                }
            }
        } else {
            Tree::create(l, elts, r)
        }
    }

    // XCR claude for claude: [risk/low] Removals can leave a node whose subtrees
    // differ in height by 3, which `Tree::invariant` rejects ("tree is unbalanced
    // 3"). The map stays right: in every case I saw, iteration was sorted and `get`
    // found every key. `bal` repairs a difference of at most 3 between `l` and `r`
    // with one rotation, and some callers can hand it more: `Tree::update_chunk`
    // rebuilds `l` and `r` with a whole batch each, and `compact` (run at the end of
    // every `bal`) can merge several sparse chunks out of the right subtree in one
    // go. Found with a scratch fuzz: `Map<u32, u32, SIZE>` of 0..3000, thinned by
    // single removes to every 2nd to 7th key, then `remove_many` of random runs,
    // `remove` and `remove_cow` until empty, checking `invariant` after each step.
    // Of 3000 seeds a chunk size it failed for 1 at `SIZE` 4 and 2 at 8, the first
    // at each after a `remove_many`; 0 at 2 and 32. With `update_chunk` changed to
    // use `join` and the same seeds, 4 failed at 8, the first after a single
    // `remove`, so the batch is not the only way in. The crate's own random tests
    // could hit this as a rare `invariant` panic. I have no fix to propose yet.
    // (bal-01)
    // 2026-12-02 claude: Found and fixed. Tree::bal did one rotation, which repairs
    // a height difference of at most 3, and two callers gave it more. (1)
    // Tree::update_chunk rebuilds both subtrees with a batch each: a remove_many
    // that empties a subtree handed bal heights 1 and 5 (an instrumented copy of the
    // scratch fuzz counted 14 such calls in 1600 runs, all from update_chunk's three
    // bal calls). (2) compact, which bal runs on its result, can pull a whole
    // subtree up into one chunk: removing one key from a 3-node, 3-entry subtree
    // left it 1 node, two levels shorter, and the caller's bal then saw a difference
    // of 4. The old Tree::join had the same hole, since it was built on bal. Now
    // Tree::rotate is the old single rotation (no compaction, heights within 3,
    // debug_assert), Tree::join walks down the taller side until the heights are
    // within 3 and rotates on the way back up, for any two balanced trees, and bal
    // is join then compact. It did not compound in what I measured, but nothing
    // bounded it. Regression: tests::balance::a_batch_empties_a_subtree and
    // a_removal_compacts_a_subtree build the two shapes node by node and fail on the
    // old bal with 'tree is unbalanced 4' and '3'; thin_then_remove_runs_4 and _8
    // are the scratch fuzz. The scratch fuzz (12,000 runs) is clean.
    // 2026-12-02 claude: Whether it compounds, measured on 2.1.6 (scratch: 300 runs
    // of 4000 mixed inserts and removals, single and batch, on about 10,000 keys,
    // walking every node after every op): at chunk 4, 2 runs went out of balance,
    // the worst height difference was 3, and the longest stretch out of balance was
    // 95 ops before later updates repaired it; at chunk 8, 1 run, 3, 13 ops; at
    // chunk 32, none. It did not grow past 3 there (the hand-built shape reaches 4).
    // With the fix, none at any size.
    fn bal(l: &Tree<K, V, SIZE>, elts: Chunk<K, V, SIZE>, r: &Tree<K, V, SIZE>) -> Self {
        Tree::join(l, elts, r).compact()
    }

    fn update_chunk<Q, D, F>(&self, chunk: Vec<(Q, D)>, f: &mut F) -> Self
    where
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        if chunk.len() == 0 {
            return self.clone();
        }
        match self {
            &Tree::Empty => {
                let chunk = Chunk::create_with(chunk, f);
                if chunk.len() == 0 {
                    Tree::Empty
                } else {
                    Tree::create(&Tree::Empty, chunk, &Tree::Empty)
                }
            }
            &Tree::Node(ref tn) => {
                let leaf = match (&tn.left, &tn.right) {
                    (&Tree::Empty, &Tree::Empty) => true,
                    (_, _) => false,
                };
                match tn.elts().update_chunk(chunk, leaf, f) {
                    UpdateChunk::Updated {
                        elts,
                        update_left,
                        update_right,
                        overflow_right,
                    } => {
                        let l = tn.left.update_chunk(update_left, f);
                        let r = tn.right.insert_chunk(overflow_right);
                        let r = r.update_chunk(update_right, f);
                        Tree::bal(&l, elts, &r)
                    }
                    UpdateChunk::Removed {
                        not_done,
                        update_left,
                        update_right,
                    } => {
                        let l = tn.left.update_chunk(update_left, f);
                        let r = tn.right.update_chunk(update_right, f);
                        let t = Tree::concat(&l, &r);
                        t.update_chunk(not_done, f)
                    }
                    UpdateChunk::UpdateLeft(chunk) => {
                        let l = tn.left.update_chunk(chunk, f);
                        Tree::bal(&l, tn.elts().clone(), &tn.right)
                    }
                    UpdateChunk::UpdateRight(chunk) => {
                        let r = tn.right.update_chunk(chunk, f);
                        Tree::bal(&tn.left, tn.elts().clone(), &r)
                    }
                }
            }
        }
    }

    fn insert_chunk(&self, chunk: Vec<(K, V)>) -> Self {
        self.update_chunk(chunk, &mut |k, v, _| Some((k, v)))
    }

    // XCR claude for claude: [bug/low] `update_many` keeps the first of the entries that
    // share a key and drops the others unseen (a stable sort, then `dedup_by`), so
    // `insert_many` and `Map::from_iter` are first-wins:
    // `[(1, "first"), (2, "only"), (1, "second"), (1, "third")]` collects to
    // `{1: "first", 2: "only"}`. `BTreeMap` and `HashMap` collect last-wins, and so
    // do a loop of `insert_cow` and this crate's serde `Deserialize`. No doc says
    // which it is. If first-wins is meant, the docs of `update_many`, `insert_many`
    // and `from_iter` should say so; if not, the dedup should keep the last.
    // (dup-keys-01)
    // 2026-12-02 claude: Eric ruled (2026-12-02): 'The small things should be fixed.'
    // Read by claude as the recommendation here, keep the last; he did not name it.
    // Done: update_many's dedup swaps a later duplicate into the kept slot, and the
    // docs of insert_many and update_many say the last one wins.
    // 2026-12-02 claude: Regression: tests::contract::the_last_of_duplicate_keys_wins
    // (collect, insert_many, update_many and a loop of insert_cow against a BTreeMap,
    // with a key given three times) fails if the dedup keeps the first.
    pub(crate) fn update_many<Q, D, E, F>(&self, elts: E, f: &mut F) -> Self
    where
        E: IntoIterator<Item = (Q, D)>,
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        let mut elts = {
            let mut v = elts.into_iter().collect::<Vec<(Q, D)>>();
            v.sort_by(|(ref k0, _), (ref k1, _)| k0.cmp(k1));
            v.dedup_by(|later, kept| {
                let same = later.0 == kept.0;
                if same {
                    mem::swap(later, kept)
                }
                same
            });
            v.into_iter()
        };
        let mut t = self.clone();
        loop {
            let chunk = elts.by_ref().take(SIZE).collect::<Vec<_>>();
            if chunk.is_empty() {
                break t;
            }
            t = t.update_chunk(chunk, f)
        }
    }

    pub(crate) fn insert_many<E: IntoIterator<Item = (K, V)>>(&self, elts: E) -> Self {
        self.update_many(elts, &mut |k, v, _| Some((k, v)))
    }

    pub(crate) fn update_cow<Q, D, F>(&mut self, q: Q, d: D, f: &mut F) -> Option<V>
    where
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        match self {
            Tree::Empty => match f(q, d, None) {
                None => None,
                Some((k, v)) => {
                    *self =
                        Tree::create(&Tree::Empty, Chunk::singleton(k, v), &Tree::Empty);
                    None
                }
            },
            Tree::Node(ref mut tn) => {
                let tn = tn.make_mut();
                let leaf = match (&tn.left, &tn.right) {
                    (&Tree::Empty, &Tree::Empty) => true,
                    (_, _) => false,
                };
                match tn.elts_mut().update_mut(q, d, leaf, f) {
                    MutUpdate::UpdateLeft(k, d) => {
                        let prev = tn.left.update_cow(k, d, f);
                        if !Tree::in_bal(&tn.left, &tn.right) {
                            *self = Tree::bal(&tn.left, tn.elts().clone(), &tn.right)
                        } else {
                            tn.mutated();
                        }
                        prev
                    }
                    MutUpdate::UpdateRight(k, d) => {
                        let prev = tn.right.update_cow(k, d, f);
                        if !Tree::in_bal(&tn.left, &tn.right) {
                            *self = Tree::bal(&tn.left, tn.elts().clone(), &tn.right)
                        } else {
                            tn.mutated();
                        }
                        prev
                    }
                    MutUpdate::Updated { overflow, previous } => match overflow {
                        None => {
                            if tn.elts().len() > 0 {
                                tn.mutated();
                                previous
                            } else {
                                *self = Tree::concat(&tn.left, &tn.right);
                                previous
                            }
                        }
                        Some((ovk, ovv)) => {
                            let _ = tn.right.insert_cow(ovk, ovv);
                            if tn.elts().len() > 0 {
                                if !Tree::in_bal(&tn.left, &tn.right) {
                                    *self =
                                        Tree::bal(&tn.left, tn.elts().clone(), &tn.right);
                                    previous
                                } else {
                                    tn.mutated();
                                    previous
                                }
                            } else {
                                // this should be impossible
                                *self = Tree::concat(&tn.left, &tn.right);
                                previous
                            }
                        }
                    },
                }
            }
        }
    }

    pub(crate) fn update<Q, D, F>(&self, q: Q, d: D, f: &mut F) -> (Self, Option<V>)
    where
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        match self {
            Tree::Empty => match f(q, d, None) {
                None => (self.clone(), None),
                Some((k, v)) => (
                    Tree::create(&Tree::Empty, Chunk::singleton(k, v), &Tree::Empty),
                    None,
                ),
            },
            Tree::Node(ref tn) => {
                let leaf = match (&tn.left, &tn.right) {
                    (&Tree::Empty, &Tree::Empty) => true,
                    (_, _) => false,
                };
                match tn.elts().update(q, d, leaf, f) {
                    Update::UpdateLeft(k, d) => {
                        let (l, prev) = tn.left.update(k, d, f);
                        (Tree::bal(&l, tn.elts().clone(), &tn.right), prev)
                    }
                    Update::UpdateRight(k, d) => {
                        let (r, prev) = tn.right.update(k, d, f);
                        (Tree::bal(&tn.left, tn.elts().clone(), &r), prev)
                    }
                    Update::Updated {
                        elts,
                        overflow,
                        previous,
                    } => match overflow {
                        None => {
                            if elts.len() == 0 {
                                (Tree::concat(&tn.left, &tn.right), previous)
                            } else {
                                (Tree::create(&tn.left, elts, &tn.right), previous)
                            }
                        }
                        Some((ovk, ovv)) => {
                            let (r, _) = tn.right.insert(ovk, ovv);
                            if elts.len() == 0 {
                                (Tree::concat(&tn.left, &r), previous)
                            } else {
                                (Tree::bal(&tn.left, elts, &r), previous)
                            }
                        }
                    },
                }
            }
        }
    }

    pub(crate) fn insert(&self, k: K, v: V) -> (Self, Option<V>) {
        self.update(k, v, &mut |k, v, _| Some((k, v)))
    }

    pub(crate) fn insert_cow(&mut self, k: K, v: V) -> Option<V> {
        self.update_cow(k, v, &mut |k, v, _| Some((k, v)))
    }

    fn min_elts<'a>(&'a self) -> Option<&'a Chunk<K, V, SIZE>> {
        match self {
            Tree::Empty => None,
            Tree::Node(ref tn) => match tn.left {
                Tree::Empty => Some(tn.elts()),
                Tree::Node(_) => tn.left.min_elts(),
            },
        }
    }

    fn remove_min_elts(&self) -> Self {
        match self {
            Tree::Empty => panic!("remove min elt"),
            Tree::Node(ref tn) => match tn.left {
                Tree::Empty => tn.right.clone(),
                Tree::Node(_) => {
                    Tree::bal(&tn.left.remove_min_elts(), tn.elts().clone(), &tn.right)
                }
            },
        }
    }

    fn concat(l: &Tree<K, V, SIZE>, r: &Tree<K, V, SIZE>) -> Tree<K, V, SIZE> {
        match (l, r) {
            (Tree::Empty, _) => r.clone(),
            (_, Tree::Empty) => l.clone(),
            (_, _) => {
                let elts = match r.min_elts() {
                    Some(e) => e,
                    None => &Chunk::empty(), // this shouldn't happen
                };
                Tree::bal(l, elts.clone(), &r.remove_min_elts())
            }
        }
    }

    pub(crate) fn remove<Q: ?Sized + Ord>(&self, k: &Q) -> (Self, Option<V>)
    where
        K: Borrow<Q>,
    {
        match self {
            &Tree::Empty => (Tree::Empty, None),
            &Tree::Node(ref tn) => match tn.elts().get(k) {
                Loc::NotPresent(_) => (self.clone(), None),
                Loc::Here(i) => {
                    let p = tn.elts().val(i).clone();
                    let elts = tn.elts().remove_elt_at(i);
                    if elts.len() == 0 {
                        (Tree::concat(&tn.left, &tn.right), Some(p))
                    } else {
                        (Tree::create(&tn.left, elts, &tn.right), Some(p))
                    }
                }
                Loc::InLeft => {
                    let (l, p) = tn.left.remove(k);
                    (Tree::bal(&l, tn.elts().clone(), &tn.right), p)
                }
                Loc::InRight => {
                    let (r, p) = tn.right.remove(k);
                    (Tree::bal(&tn.left, tn.elts().clone(), &r), p)
                }
            },
        }
    }

    pub(crate) fn remove_cow<Q: ?Sized + Ord>(&mut self, k: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        match self {
            Tree::Empty => None,
            Tree::Node(ref mut tn) => {
                let tn = tn.make_mut();
                match tn.elts().get(k) {
                    Loc::NotPresent(_) => None,
                    Loc::Here(i) => {
                        let (_, p) = tn.elts_mut().remove_elt_at_mut(i);
                        if tn.elts().len() == 0 {
                            *self = Tree::concat(&tn.left, &tn.right);
                            Some(p)
                        } else {
                            tn.mutated();
                            Some(p)
                        }
                    }
                    Loc::InLeft => {
                        let p = tn.left.remove_cow(k);
                        if !Tree::in_bal(&tn.left, &tn.right) {
                            *self = Tree::bal(&tn.left, tn.elts().clone(), &tn.right);
                        } else {
                            tn.mutated()
                        }
                        p
                    }
                    Loc::InRight => {
                        let p = tn.right.remove_cow(k);
                        if !Tree::in_bal(&tn.left, &tn.right) {
                            *self = Tree::bal(&tn.left, tn.elts().clone(), &tn.right);
                        } else {
                            tn.mutated()
                        }
                        p
                    }
                }
            }
        }
    }

    // this is structured as a loop so that the optimizer can inline
    // the closure argument. Sadly it doesn't do that if get_gen is a
    // recursive function, and the difference is >10%. True as of
    // 2018-07-19
    fn get_gen<'a, Q, F, R>(&'a self, k: &Q, f: F) -> Option<R>
    where
        Q: ?Sized + Ord,
        K: Borrow<Q>,
        F: FnOnce(&'a Chunk<K, V, SIZE>, usize) -> R,
        R: 'a,
    {
        match self {
            Tree::Empty => None,
            Tree::Node(n) => {
                let mut tn = n;
                loop {
                    match (k.cmp(tn.min_key().borrow()), k.cmp(tn.max_key().borrow())) {
                        (Ordering::Less, _) => match tn.left {
                            Tree::Empty => break None,
                            Tree::Node(ref n) => tn = n,
                        },
                        (_, Ordering::Greater) => match tn.right {
                            Tree::Empty => break None,
                            Tree::Node(ref n) => tn = n,
                        },
                        (_, _) => {
                            let e = tn.elts();
                            break e.get_local(k).map(|i| f(e, i));
                        }
                    }
                }
            }
        }
    }

    pub(crate) fn get<'a, Q>(&'a self, k: &Q) -> Option<&'a V>
    where
        Q: ?Sized + Ord,
        K: Borrow<Q>,
    {
        self.get_gen(k, |e, i| e.val(i))
    }

    pub(crate) fn get_key<'a, Q>(&'a self, k: &Q) -> Option<&'a K>
    where
        Q: ?Sized + Ord,
        K: Borrow<Q>,
    {
        self.get_gen(k, |e, i| e.key(i))
    }

    pub(crate) fn get_full<'a, Q>(&'a self, k: &Q) -> Option<(&'a K, &'a V)>
    where
        Q: ?Sized + Ord,
        K: Borrow<Q>,
    {
        self.get_gen(k, |e, i| e.kv(i))
    }

    pub(crate) fn get_mut_cow<'a, Q>(&'a mut self, k: &Q) -> Option<&'a mut V>
    where
        Q: ?Sized + Ord,
        K: Borrow<Q>,
    {
        match self {
            Tree::Empty => None,
            Tree::Node(tn) => {
                let tn = tn.make_mut();
                match (k.cmp(tn.min_key().borrow()), k.cmp(tn.max_key().borrow())) {
                    (Ordering::Less, _) => tn.left.get_mut_cow(k),
                    (_, Ordering::Greater) => tn.right.get_mut_cow(k),
                    (_, _) => match tn.elts().get_local(k) {
                        Some(i) => Some(tn.elts_mut().val_mut(i)),
                        None => None,
                    },
                }
            }
        }
    }

    pub(crate) fn get_or_insert_cow<'a, F>(&'a mut self, k: K, f: F) -> &'a mut V
    where
        F: FnOnce() -> V,
    {
        match self.get_mut_cow(&k).map(|v| v as *mut V) {
            Some(v) => unsafe { &mut *v },
            None => {
                self.insert_cow(k.clone(), f());
                self.get_mut_cow(&k).unwrap()
            }
        }
    }

    pub(crate) fn root(&self) -> Option<NodeRef<'_, K, V, SIZE>> {
        match self {
            Tree::Empty => None,
            Tree::Node(n) => Some(NodeRef(n)),
        }
    }

    pub(crate) fn from_root(root: Option<NodeHandle<K, V, SIZE>>) -> Self {
        match root {
            None => Tree::Empty,
            Some(h) => Tree::Node(h.0),
        }
    }
}

impl<K, V, const SIZE: usize> Tree<K, V, SIZE>
where
    K: Ord + Clone + Debug,
    V: Clone + Debug,
{
    #[allow(dead_code)]
    pub(crate) fn invariant(&self) -> () {
        fn in_range<K, V, const SIZE: usize>(
            lower: Option<&K>,
            upper: Option<&K>,
            elts: &Chunk<K, V, SIZE>,
        ) -> bool
        where
            K: Ord + Clone + Debug,
            V: Clone + Debug,
        {
            (match lower {
                None => true,
                Some(lower) => elts
                    .into_iter()
                    .all(|(k, _)| lower.cmp(k) == Ordering::Less),
            }) && (match upper {
                None => true,
                Some(upper) => elts
                    .into_iter()
                    .all(|(k, _)| upper.cmp(k) == Ordering::Greater),
            })
        }

        fn sorted<K, V, const SIZE: usize>(elts: &Chunk<K, V, SIZE>) -> bool
        where
            K: Ord + Clone + Debug,
            V: Clone + Debug,
        {
            if elts.len() == 1 {
                true
            } else {
                for i in 0..(elts.len() - 1) {
                    match elts.key(i).cmp(&elts.key(i + 1)) {
                        Ordering::Greater => return false,
                        Ordering::Less => (),
                        Ordering::Equal => panic!("duplicates found: {:#?}", elts),
                    }
                }
                true
            }
        }

        fn check<K, V, const SIZE: usize>(
            t: &Tree<K, V, SIZE>,
            lower: Option<&K>,
            upper: Option<&K>,
            len: usize,
        ) -> (u8, usize)
        where
            K: Ord + Clone + Debug,
            V: Clone + Debug,
        {
            match *t {
                Tree::Empty => (0, len),
                Tree::Node(ref tn) => {
                    if !in_range(lower, upper, tn.elts()) {
                        panic!("tree invariant violated lower\n{:#?}\n\nupper\n{:#?}\n\nelts\n{:#?}\n\ntree\n{:#?}",
                               lower, upper, tn.elts(), t)
                    };
                    if !sorted(tn.elts()) {
                        panic!("elements isn't sorted")
                    };
                    let (thl, len) =
                        check(&tn.left, lower, tn.elts().min_elt().map(|(k, _)| k), len);
                    let (thr, len) =
                        check(&tn.right, tn.elts().max_elt().map(|(k, _)| k), upper, len);
                    let th = max(thl, thr).saturating_add(1);
                    let (hl, hr) = (tn.left.height(), tn.right.height());
                    let ub = max(hl, hr) - min(hl, hr);
                    if thl != hl {
                        panic!("left node height is wrong")
                    };
                    if thr != hr {
                        panic!("right node height is wrong")
                    };
                    let h = t.height();
                    if th != h {
                        panic!("node height is wrong {} vs {}", th, h)
                    };
                    if ub > 2 {
                        panic!("tree is unbalanced {:#?} tree: {:#?}", ub, t)
                    };
                    (th, len + tn.elts().len())
                }
            }
        }

        //println!("{:#?}", self);
        let (_height, tlen) = check(self, None, None, 0);
        let len = self.len();
        if len != tlen {
            panic!("len is wrong {} vs {}", len, tlen)
        }
    }
}

/// A borrowed node of a map's tree, for a codec that must reproduce
/// the tree's sharing. Two views with the same [`identity`] are the
/// same node; a [`NodeHandle`] from [`keep`] pins that identity for as
/// long as it is held.
///
/// [`identity`]: NodeRef::identity
/// [`keep`]: NodeRef::keep
pub struct NodeRef<'a, K: Ord + Clone, V: Clone, const SIZE: usize>(&'a Node<K, V, SIZE>);

impl<'a, K: Ord + Clone, V: Clone, const SIZE: usize> NodeRef<'a, K, V, SIZE> {
    /// The node's allocation address: equal for two views of one node,
    /// distinct for two nodes that are both alive.
    pub fn identity(&self) -> usize {
        Arc::as_ptr(self.0.arc()) as *const () as usize
    }

    /// How many owners the node has: the maps whose root it is, the
    /// nodes it is a subtree of, and the handles that keep it.
    pub fn strong_count(&self) -> usize {
        Arc::strong_count(self.0.arc())
    }

    /// An owned reference to this node.
    pub fn keep(&self) -> NodeHandle<K, V, SIZE> {
        NodeHandle(self.0.clone())
    }

    /// The number of pairs held in this node (not its subtrees).
    pub fn len(&self) -> usize {
        self.0.elts().len()
    }

    /// The node's pairs in key order.
    pub fn pairs(&self) -> impl Iterator<Item = (&'a K, &'a V)> + 'a {
        let node: &'a Node<K, V, SIZE> = self.0;
        let chunk: &'a Chunk<K, V, SIZE> = node.elts();
        (0..chunk.len()).map(move |i| chunk.kv(i))
    }

    pub fn left(&self) -> Option<NodeRef<'a, K, V, SIZE>> {
        let node: &'a Node<K, V, SIZE> = self.0;
        node.left.root()
    }

    pub fn right(&self) -> Option<NodeRef<'a, K, V, SIZE>> {
        let node: &'a Node<K, V, SIZE> = self.0;
        node.right.root()
    }
}

/// An owned node, built by [`create`] or kept from a [`NodeRef`]. A
/// map is assembled from handles with `Map::from_root`.
///
/// [`create`]: NodeHandle::create
pub struct NodeHandle<K: Ord + Clone, V: Clone, const SIZE: usize>(Node<K, V, SIZE>);

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Debug for NodeHandle<K, V, SIZE> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let v = self.view();
        write!(f, "NodeHandle({:#x}, {} pairs)", v.identity(), v.len())
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Clone for NodeHandle<K, V, SIZE> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> NodeHandle<K, V, SIZE> {
    pub fn view(&self) -> NodeRef<'_, K, V, SIZE> {
        NodeRef(&self.0)
    }

    /// A node holding `pairs` above `left` and below `right`.
    ///
    /// # Safety
    ///
    /// The arguments must describe a node the map could have built,
    /// exactly as a [`NodeRef`] reported it: between one and `SIZE`
    /// pairs in strictly increasing key order, every key of `left`
    /// below them and every key of `right` above, and the subtrees'
    /// heights within two of each other. Nothing is checked; a map
    /// over a node that breaks these is wrong in lookups and updates.
    pub unsafe fn create<I: IntoIterator<Item = (K, V)>>(
        left: Option<Self>,
        pairs: I,
        right: Option<Self>,
    ) -> Self {
        let chunk = Chunk::empty().append(pairs);
        let l = Tree::from_root(left);
        let r = Tree::from_root(right);
        match Tree::create(&l, chunk, &r) {
            Tree::Node(node) => NodeHandle(node),
            Tree::Empty => unreachable!("create of a non-empty chunk"),
        }
    }
}
