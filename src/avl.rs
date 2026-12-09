#[cfg(feature = "gc")]
use crate::ptr::GcMode;
use crate::{
    chunk::{Chunk, Loc, MutUpdate, Update, UpdateChunk},
    ptr::{AcyclicGuardToken, PtrAlloc, PtrMode, SharedPtr, SharedPtrAlloc},
};
use alloc::vec::Vec;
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
    ptr::NonNull,
    slice,
};

#[cfg(feature = "pool")]
use core::mem::{ManuallyDrop, MaybeUninit};
#[cfg(feature = "pool")]
use poolshark::{
    local::{insert_raw, try_take},
    Discriminant, IsoPoolable, Poolable,
};

// until we get 128 bit machines with exabytes of memory
const MAX_DEPTH: usize = 64;

fn pack_height_and_size(height: u8, size: usize) -> u64 {
    let size = size as u64;
    assert!((size & 0x00ffffff_ffffffff) == size);
    ((height as u64) << 56) | size
}

/// What a node holds in a tree and not in the pool
#[cfg(feature = "pool")]
#[repr(C)]
struct Live<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> {
    elts: Chunk<K, V, P, SIZE>,
    min_key: K,
    max_key: K,
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for Live<K, V, P, SIZE>
{
    fn clone(&self) -> Self {
        Self {
            elts: self.elts.clone(),
            min_key: self.min_key.clone(),
            max_key: self.max_key.clone(),
        }
    }
}

#[cfg(feature = "pool")]
#[repr(C)]
pub struct NodeInner<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
{
    // initialized exactly when height_and_size > 0
    live: MaybeUninit<Live<K, V, P, SIZE>>,
    left: Tree<K, V, P, SIZE>,
    right: Tree<K, V, P, SIZE>,
    height_and_size: u64,
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for NodeInner<K, V, P, SIZE>
{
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
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Drop
    for NodeInner<K, V, P, SIZE>
{
    fn drop(&mut self) {
        unsafe { self.reset() }
    }
}

#[cfg(not(feature = "pool"))]
#[repr(C)]
pub struct NodeInner<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
{
    elts: Chunk<K, V, P, SIZE>,
    min_key: K,
    max_key: K,
    left: Tree<K, V, P, SIZE>,
    right: Tree<K, V, P, SIZE>,
    height_and_size: u64,
}

#[cfg(not(feature = "pool"))]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for NodeInner<K, V, P, SIZE>
{
    fn clone(&self) -> Self {
        Self {
            elts: self.elts.clone(),
            min_key: self.min_key.clone(),
            max_key: self.max_key.clone(),
            left: self.left.clone(),
            right: self.right.clone(),
            height_and_size: self.height_and_size,
        }
    }
}

#[cfg(feature = "gc")]
unsafe impl<K, V, const SIZE: usize> trashpit::Trace for NodeInner<K, V, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    const MAY_CYCLE: bool = K::MAY_CYCLE || V::MAY_CYCLE;

    #[inline]
    fn is_acyclic(&self) -> bool {
        if !Self::MAY_CYCLE {
            return true;
        }
        #[cfg(feature = "pool")]
        if self.height_and_size == 0 {
            return true;
        }
        self.elts().is_acyclic()
            && self.min_key().is_acyclic()
            && self.max_key().is_acyclic()
            && self.left.is_acyclic()
            && self.right.is_acyclic()
    }

    #[inline]
    fn trace(&self, visitor: &mut trashpit::Visitor<'_>) -> trashpit::TraceResult {
        if !Self::MAY_CYCLE {
            return Ok(());
        }
        #[cfg(feature = "pool")]
        if self.height_and_size == 0 {
            return Ok(());
        }
        self.elts().trace(visitor)?;
        self.min_key().trace(visitor)?;
        self.max_key().trace(visitor)?;
        self.left.trace(visitor)?;
        self.right.trace(visitor)
    }
}

#[cfg(feature = "pool")]
#[repr(transparent)]
pub(crate) struct Node<
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
>(ManuallyDrop<P::NodePtr>);

#[cfg(not(feature = "pool"))]
#[repr(transparent)]
pub(crate) struct Node<
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
>(P::NodePtr);

#[cfg(feature = "gc")]
unsafe impl<K, V, const SIZE: usize> trashpit::Trace for Node<K, V, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    const MAY_CYCLE: bool = K::MAY_CYCLE || V::MAY_CYCLE;

    #[inline]
    fn is_acyclic(&self) -> bool {
        self.0.is_acyclic()
    }

    #[inline]
    fn trace(&self, visitor: &mut trashpit::Visitor<'_>) -> trashpit::TraceResult {
        self.0.trace(visitor)
    }
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Poolable
    for Node<K, V, P, SIZE>
{
    fn capacity(&self) -> usize {
        1
    }

    fn empty() -> Self {
        unreachable!()
    }

    fn really_dropped(&mut self) -> bool {
        unreachable!()
    }

    fn reset(&mut self) {
        unreachable!()
    }
}

#[cfg(feature = "pool")]
unsafe impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
    IsoPoolable for Node<K, V, P, SIZE>
{
    const DISCRIMINANT: Option<Discriminant> =
        Discriminant::new_p2_size::<K, V, SIZE>(P::NODE_POOL_LOC);
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Drop
    for Node<K, V, P, SIZE>
{
    fn drop(&mut self) {
        // an ordinary local: if `reset` unwinds, this drops what it did not reach
        let mut ptr = unsafe { ManuallyDrop::take(&mut self.0) };
        let empty = {
            if let Some((inner, guard)) = ptr.ptr_get_mut_acyclic() {
                unsafe { inner.reset() };
                unsafe { guard.keep_acyclic() };
                true
            } else {
                false
            }
        };
        if empty {
            if let Some(mut n) = unsafe { insert_raw(Self(ManuallyDrop::new(ptr))) } {
                unsafe { ManuallyDrop::drop(&mut n.0) };
                mem::forget(n); // don't call ourselves recursively
            }
        }
    }
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for Node<K, V, P, SIZE>
{
    fn clone(&self) -> Self {
        Self(ManuallyDrop::new((*self.0).clone()))
    }
}

#[cfg(not(feature = "pool"))]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for Node<K, V, P, SIZE>
{
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Deref
    for Node<K, V, P, SIZE>
{
    type Target = NodeInner<K, V, P, SIZE>;

    fn deref(&self) -> &Self::Target {
        &*self.0
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
    Node<K, V, P, SIZE>
{
    fn downgrade(&self) -> WeakNode<K, V, P, SIZE> {
        WeakNode(self.0.ptr_downgrade())
    }

    #[cfg(feature = "pool")]
    fn ptr(&self) -> &P::NodePtr {
        &self.0
    }

    #[cfg(not(feature = "pool"))]
    fn ptr(&self) -> &P::NodePtr {
        &self.0
    }

    #[inline]
    fn refresh_acyclic(&mut self) {
        self.0.ptr_refresh_acyclic();
    }

    #[cfg(feature = "gc")]
    fn refresh_acyclic_deep(&mut self) {
        if self.0.ptr_is_acyclic() {
            return;
        }
        if let Some(inner) = self.0.ptr_get_mut() {
            inner.left.refresh_acyclic();
            inner.right.refresh_acyclic();
            if !inner.elts().is_acyclic_fast() {
                inner.elts_mut().refresh_acyclic();
            }
            self.0.ptr_refresh_acyclic();
        }
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrAlloc<K, V, SIZE>, const SIZE: usize>
    Node<K, V, P, SIZE>
{
    #[cfg(feature = "pool")]
    fn take_empty() -> Self {
        try_take::<Self>().unwrap_or_else(|| {
            let n = NodeInner {
                live: MaybeUninit::zeroed(),
                left: Tree::Empty,
                right: Tree::Empty,
                height_and_size: 0,
            };
            Node(ManuallyDrop::new(P::NodePtr::ptr_new(n)))
        })
    }

    #[cfg(feature = "pool")]
    #[cold]
    #[inline(never)]
    fn clone_unique_acyclic(&mut self) {
        let was = self.0.ptr_is_acyclic();
        let mut n = Self::take_empty();
        unsafe { n.0.ptr_set_acyclic(was) };
        {
            let (inner, guard) = n.0.ptr_get_mut_acyclic().unwrap();
            *inner = (**self.0).clone();
            unsafe { guard.keep_acyclic() };
        }
        *self = n;
    }

    #[cfg(feature = "pool")]
    #[inline]
    fn make_mut_acyclic(
        &mut self,
    ) -> (
        &mut NodeInner<K, V, P, SIZE>,
        <P::NodePtr as SharedPtr<NodeInner<K, V, P, SIZE>>>::AcyclicGuard<'_>,
    ) {
        let ptr: *mut P::NodePtr = &mut *self.0;
        if let Some(pair) = unsafe { (*ptr).ptr_get_mut_acyclic() } {
            return pair;
        }
        self.clone_unique_acyclic();
        (*self.0).ptr_get_mut_acyclic().unwrap()
    }

    #[cfg(not(feature = "pool"))]
    #[inline]
    fn make_mut_acyclic(
        &mut self,
    ) -> (
        &mut NodeInner<K, V, P, SIZE>,
        <P::NodePtr as SharedPtr<NodeInner<K, V, P, SIZE>>>::AcyclicGuard<'_>,
    ) {
        self.0.ptr_make_mut_acyclic()
    }

    #[cfg(feature = "pool")]
    fn make_mut<'a>(&'a mut self) -> &'a mut NodeInner<K, V, P, SIZE> {
        let ptr: *mut P::NodePtr = &mut *self.0;
        if let Some(t) = unsafe { (*ptr).ptr_get_mut() } {
            return t;
        }
        let mut n = Self::take_empty();
        *n.0.ptr_get_mut().unwrap() = (**self.0).clone();
        *self = n;
        (*self.0).ptr_get_mut().unwrap()
    }

    #[cfg(not(feature = "pool"))]
    fn make_mut(&mut self) -> &mut NodeInner<K, V, P, SIZE> {
        self.0.ptr_make_mut()
    }

    // The pointer is the smart pointer's own, not one made from the reference
    // `make_mut` returns, so a later `make_mut` of this node leaves it valid.
    fn make_mut_ptr(&mut self) -> NodeMut<K, V, P, SIZE> {
        self.make_mut();
        NodeMut(unsafe { NonNull::new_unchecked(self.ptr().ptr_as_ptr() as *mut _) })
    }
}

pub(crate) struct WeakNode<
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
>(<P::NodePtr as SharedPtr<NodeInner<K, V, P, SIZE>>>::Weak);

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for WeakNode<K, V, P, SIZE>
{
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

#[cfg(feature = "gc")]
unsafe impl<K, V, const SIZE: usize> trashpit::Trace for WeakNode<K, V, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    const MAY_CYCLE: bool = false;

    #[inline(always)]
    fn is_acyclic(&self) -> bool {
        true
    }

    #[inline(always)]
    fn trace(&self, _visitor: &mut trashpit::Visitor<'_>) -> trashpit::TraceResult {
        Ok(())
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
    WeakNode<K, V, P, SIZE>
{
    fn upgrade(&self) -> Option<Node<K, V, P, SIZE>> {
        #[cfg(feature = "pool")]
        {
            P::NodePtr::ptr_upgrade(&self.0).map(|n| Node(ManuallyDrop::new(n)))
        }
        #[cfg(not(feature = "pool"))]
        {
            P::NodePtr::ptr_upgrade(&self.0).map(Node)
        }
    }
}

impl<K, V, P, const SIZE: usize> NodeInner<K, V, P, SIZE>
where
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
{
    #[cfg(feature = "pool")]
    unsafe fn reset(&mut self) {
        if self.height_and_size > 0 {
            // Not live from here on, so a drop that panics below leaves nothing
            // to drop twice; what it leaves undropped is still in the node.
            self.height_and_size = 0;
            let mut drop_contents = || {
                unsafe { self.live.assume_init_drop() }
                self.left = Tree::Empty;
                self.right = Tree::Empty;
            };
            if mem::needs_drop::<K>() || mem::needs_drop::<V>() {
                stacker::maybe_grow(64 * 1024, 1024 * 1024, drop_contents)
            } else {
                drop_contents()
            }
        }
    }

    // a node that is not in the pool is live
    #[cfg(feature = "pool")]
    fn live(&self) -> &Live<K, V, P, SIZE> {
        unsafe { self.live.assume_init_ref() }
    }

    #[cfg(feature = "pool")]
    fn live_mut(&mut self) -> &mut Live<K, V, P, SIZE> {
        unsafe { self.live.assume_init_mut() }
    }

    #[cfg(feature = "pool")]
    fn elts(&self) -> &Chunk<K, V, P, SIZE> {
        &self.live().elts
    }

    #[cfg(not(feature = "pool"))]
    fn elts(&self) -> &Chunk<K, V, P, SIZE> {
        &self.elts
    }

    #[cfg(feature = "pool")]
    fn elts_mut(&mut self) -> &mut Chunk<K, V, P, SIZE> {
        &mut self.live_mut().elts
    }

    #[cfg(not(feature = "pool"))]
    fn elts_mut(&mut self) -> &mut Chunk<K, V, P, SIZE> {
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

    fn update_height_and_size(&mut self) {
        self.height_and_size = pack_height_and_size(
            1 + max(self.left.height(), self.right.height()),
            self.left.len() + self.right.len(),
        );
    }

    #[cfg(feature = "pool")]
    fn mutated(&mut self) {
        self.update_height_and_size();
        let live = self.live_mut();
        if let Some((min, max)) = live.elts.min_max_key() {
            live.min_key = min;
            live.max_key = max;
        }
    }

    #[cfg(not(feature = "pool"))]
    fn mutated(&mut self) {
        self.update_height_and_size();
        if let Some((min, max)) = self.elts().min_max_key() {
            self.min_key = min;
            self.max_key = max;
        }
    }
}

#[derive(Clone)]
pub(crate) enum WeakTree<
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
> {
    Empty,
    Node(WeakNode<K, V, P, SIZE>),
}

#[cfg(feature = "gc")]
unsafe impl<K, V, const SIZE: usize> trashpit::Trace for WeakTree<K, V, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    const MAY_CYCLE: bool = false;

    #[inline(always)]
    fn is_acyclic(&self) -> bool {
        true
    }

    #[inline(always)]
    fn trace(&self, _visitor: &mut trashpit::Visitor<'_>) -> trashpit::TraceResult {
        Ok(())
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
    WeakTree<K, V, P, SIZE>
{
    pub(crate) fn upgrade(&self) -> Option<Tree<K, V, P, SIZE>> {
        match self {
            WeakTree::Empty => Some(Tree::Empty),
            WeakTree::Node(n) => n.upgrade().map(Tree::Node),
        }
    }
}

#[derive(Clone)]
pub(crate) enum Tree<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
{
    Empty,
    Node(Node<K, V, P, SIZE>),
}

#[cfg(feature = "gc")]
unsafe impl<K, V, const SIZE: usize> trashpit::Trace for Tree<K, V, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    const MAY_CYCLE: bool = K::MAY_CYCLE || V::MAY_CYCLE;

    #[inline]
    fn is_acyclic(&self) -> bool {
        match self {
            Tree::Empty => true,
            Tree::Node(n) => n.is_acyclic(),
        }
    }

    #[inline]
    fn trace(&self, visitor: &mut trashpit::Visitor<'_>) -> trashpit::TraceResult {
        match self {
            Tree::Empty => Ok(()),
            Tree::Node(n) => n.trace(visitor),
        }
    }
}

impl<K, V, P, const SIZE: usize> Hash for Tree<K, V, P, SIZE>
where
    K: Hash + Ord + Clone,
    V: Hash + Clone,
    P: PtrMode<K, V, SIZE>,
{
    fn hash<H: Hasher>(&self, state: &mut H) {
        for elt in self {
            elt.hash(state)
        }
    }
}

impl<K, V, P, const SIZE: usize> Default for Tree<K, V, P, SIZE>
where
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
{
    fn default() -> Tree<K, V, P, SIZE> {
        Tree::Empty
    }
}

impl<K, V, P, const SIZE: usize> PartialEq for Tree<K, V, P, SIZE>
where
    K: PartialEq + Ord + Clone,
    V: PartialEq + Clone,
    P: PtrMode<K, V, SIZE>,
{
    fn eq(&self, other: &Tree<K, V, P, SIZE>) -> bool {
        self.len() == other.len() && self.into_iter().zip(other).all(|(e0, e1)| e0 == e1)
    }
}

impl<K, V, P, const SIZE: usize> Eq for Tree<K, V, P, SIZE>
where
    K: Eq + Ord + Clone,
    V: Eq + Clone,
    P: PtrMode<K, V, SIZE>,
{
}

impl<K, V, P, const SIZE: usize> PartialOrd for Tree<K, V, P, SIZE>
where
    K: Ord + Clone,
    V: PartialOrd + Clone,
    P: PtrMode<K, V, SIZE>,
{
    fn partial_cmp(&self, other: &Tree<K, V, P, SIZE>) -> Option<Ordering> {
        self.into_iter().partial_cmp(other.into_iter())
    }
}

impl<K, V, P, const SIZE: usize> Ord for Tree<K, V, P, SIZE>
where
    K: Ord + Clone,
    V: Ord + Clone,
    P: PtrMode<K, V, SIZE>,
{
    fn cmp(&self, other: &Tree<K, V, P, SIZE>) -> Ordering {
        self.into_iter().cmp(other.into_iter())
    }
}

impl<K, V, P, const SIZE: usize> Debug for Tree<K, V, P, SIZE>
where
    K: Debug + Ord + Clone,
    V: Debug + Clone,
    P: PtrMode<K, V, SIZE>,
{
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.debug_map().entries(self.into_iter()).finish()
    }
}

impl<'a, Q, K, V, P, const SIZE: usize> Index<&'a Q> for Tree<K, V, P, SIZE>
where
    Q: ?Sized + Ord,
    K: Ord + Clone + Borrow<Q>,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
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

// Where a node is in its tree: its place is above every place in its left subtree
// and below every place in its right one. It is the turns of the path from the
// root, left 0 and right 1, then a 1.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Place(u64);

impl Place {
    const ROOT: Self = Place(1 << 63);

    fn child(self, side: Side) -> Self {
        let turn = (self.0 & self.0.wrapping_neg()) >> 1;
        assert!(turn != 0, "the tree is more than {} nodes deep", MAX_DEPTH);
        match side {
            Side::Left => Place(self.0 - turn),
            Side::Right => Place(self.0 + turn),
        }
    }
}

// A node as a walk of `'a` holds it: `&Node` to read the tree, `NodeMut` to copy it
// on write
trait Held<'a>: Copy {
    type Key;
    type Elts: DoubleEndedIterator;

    fn min_key(&self) -> &Self::Key;
    fn max_key(&self) -> &Self::Key;
    fn keys(&self) -> &[Self::Key];
    fn child(self, side: Side) -> Option<Self>;
    fn open(self, elts: Range<usize>) -> Self::Elts;
}

impl<'a, K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Held<'a>
    for &'a Node<K, V, P, SIZE>
{
    type Key = K;
    type Elts = ChunkIter<'a, K, V>;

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
// - the pointer is the node's own (`Node::make_mut_ptr`), and a reference
//   made from it is gone before either end makes another
// - `open` is called once for a node, and `keys` only before it
// It has no lifetime of its own: an `IterMut` keeps these in an `ArrayVec`, which has
// a destructor, and one would hold the map borrowed until the `IterMut` was dropped.
struct NodeMut<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>(
    NonNull<NodeInner<K, V, P, SIZE>>,
);

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for NodeMut<K, V, P, SIZE>
{
    fn clone(&self) -> Self {
        *self
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Copy
    for NodeMut<K, V, P, SIZE>
{
}

impl<'a, K, V, P, const SIZE: usize> Held<'a> for NodeMut<K, V, P, SIZE>
where
    K: 'a + Ord + Clone,
    V: 'a + Clone,
    P: PtrAlloc<K, V, SIZE>,
{
    type Key = K;
    type Elts = ChunkIterMut<'a, K, V>;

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
    // the nodes this end has yet to open, each under the one before it. Only the
    // last can be one whose child on this end's side is still to be pushed, and
    // `fresh` says that it is.
    stack: ArrayVec<(Place, N), MAX_DEPTH>,
    fresh: bool,
    // where the node this end opened last is, and what is left of its elements
    elts: Option<(Place, E)>,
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
        let end = || Cursor {
            stack: root.into_iter().map(|root| (Place::ROOT, root)).collect(),
            fresh: true,
            elts: None,
        };
        Walk {
            q: PhantomData,
            bounds,
            ends: Ends::Apart {
                front: end(),
                back: end(),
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

    // returns whether it pushed one
    fn push_child(
        bounds: &R,
        stack: &mut ArrayVec<(Place, N), MAX_DEPTH>,
        (place, node): (Place, N),
        side: Side,
    ) -> bool {
        let key = match side {
            Side::Left => node.min_key(),
            Side::Right => node.max_key(),
        };
        if !Self::reaches_past(bounds, side, key) {
            return false;
        }
        match node.child(side) {
            None => false,
            Some(child) => {
                stack.push((place.child(side), child));
                true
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
            let (place, node) = loop {
                let Some(&top) = me.stack.last() else {
                    // this end has opened every node inside the bounds that the
                    // other has not
                    other.stack.clear();
                    return None;
                };
                if me.fresh {
                    me.fresh = Self::push_child(bounds, &mut me.stack, top, near);
                    continue;
                }
                me.stack.pop();
                me.fresh = Self::push_child(bounds, &mut me.stack, top, near.opposite());
                let (_, node) = top;
                if Self::within(bounds, Side::Left, node.max_key())
                    && Self::within(bounds, Side::Right, node.min_key())
                {
                    break top;
                }
            };
            // Each end opens nodes in the order of their places, the front upward
            // and the back downward, whatever the bounds answer. An end stops at the
            // place of the node the other opened last, so no node is opened twice
            // even when `R` or `Q` answers differently from one call to the next.
            match other.elts.take() {
                Some((at, elts)) if at == place => *ends = Ends::Met(elts),
                at => {
                    let passed = at.as_ref().map_or(false, |(at, _)| match near {
                        Side::Left => place > *at,
                        Side::Right => place < *at,
                    });
                    other.elts = at;
                    if passed {
                        me.stack.clear();
                        other.stack.clear();
                        return None;
                    }
                    let elts = Self::trim(bounds, &node);
                    if !elts.is_empty() {
                        me.elts = Some((place, node.open(elts)));
                    }
                }
            }
        }
    }
}

pub struct Iter<'a, R, Q, K, V, P, const SIZE: usize>(
    Walk<&'a Node<K, V, P, SIZE>, ChunkIter<'a, K, V>, R, Q>,
)
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
    P: PtrMode<K, V, SIZE>;

impl<'a, R, Q, K, V, P, const SIZE: usize> Iterator for Iter<'a, R, Q, K, V, P, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
    P: PtrMode<K, V, SIZE>,
{
    type Item = (&'a K, &'a V);
    fn next(&mut self) -> Option<Self::Item> {
        self.0.step(Side::Left)
    }
}

impl<'a, R, Q, K, V, P, const SIZE: usize> DoubleEndedIterator
    for Iter<'a, R, Q, K, V, P, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
    P: PtrMode<K, V, SIZE>,
{
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.step(Side::Right)
    }
}

pub struct IterMut<'a, R, Q, K, V, P, const SIZE: usize>(
    Walk<NodeMut<K, V, P, SIZE>, ChunkIterMut<'a, K, V>, R, Q>,
    PhantomData<&'a mut Tree<K, V, P, SIZE>>,
)
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
    P: PtrMode<K, V, SIZE>;

impl<'a, R, Q, K, V, P, const SIZE: usize> Iterator for IterMut<'a, R, Q, K, V, P, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
    P: PtrAlloc<K, V, SIZE>,
{
    type Item = (&'a K, &'a mut V);
    fn next(&mut self) -> Option<Self::Item> {
        self.0.step(Side::Left)
    }
}

impl<'a, R, Q, K, V, P, const SIZE: usize> DoubleEndedIterator
    for IterMut<'a, R, Q, K, V, P, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Borrow<Q> + Ord + Clone,
    V: 'a + Clone,
    P: PtrAlloc<K, V, SIZE>,
{
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.step(Side::Right)
    }
}

impl<'a, K, V, P, const SIZE: usize> IntoIterator for &'a Tree<K, V, P, SIZE>
where
    K: 'a + Ord + Clone,
    V: 'a + Clone,
    P: PtrMode<K, V, SIZE>,
{
    type Item = (&'a K, &'a V);
    type IntoIter = Iter<'a, RangeFull, K, K, V, P, SIZE>;
    fn into_iter(self) -> Self::IntoIter {
        self.range(..)
    }
}

impl<K, V, P, const SIZE: usize> Tree<K, V, P, SIZE>
where
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
{
    pub(crate) fn new() -> Self {
        Tree::Empty
    }

    pub(crate) fn downgrade(&self) -> WeakTree<K, V, P, SIZE> {
        match self {
            Tree::Empty => WeakTree::Empty,
            Tree::Node(n) => WeakTree::Node(n.downgrade()),
        }
    }

    pub(crate) fn strong_count(&self) -> usize {
        match self {
            Tree::Empty => 0,
            Tree::Node(n) => n.ptr().ptr_strong_count(),
        }
    }

    pub(crate) fn weak_count(&self) -> usize {
        match self {
            Tree::Empty => 0,
            Tree::Node(n) => n.ptr().ptr_weak_count(),
        }
    }

    pub(crate) fn range<'a, Q, R>(&'a self, r: R) -> Iter<'a, R, Q, K, V, P, SIZE>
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

    #[inline(always)]
    fn is_acyclic_fast(&self) -> bool {
        match self {
            Tree::Empty => true,
            Tree::Node(n) => n.ptr().ptr_is_acyclic(),
        }
    }

    #[cfg(feature = "gc")]
    pub(crate) fn refresh_acyclic(&mut self) {
        if let Tree::Node(n) = self {
            n.refresh_acyclic_deep();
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
        F: FnOnce(&'a Chunk<K, V, P, SIZE>, usize) -> R,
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

    pub(crate) fn root(&self) -> Option<NodeRef<'_, K, V, P, SIZE>> {
        match self {
            Tree::Empty => None,
            Tree::Node(n) => Some(NodeRef(n)),
        }
    }

    pub(crate) fn from_root(root: Option<NodeHandle<K, V, P, SIZE>>) -> Self {
        match root {
            None => Tree::Empty,
            Some(h) => Tree::Node(h.0),
        }
    }
}

impl<K, V, P, const SIZE: usize> Tree<K, V, P, SIZE>
where
    K: Ord + Clone,
    V: Clone,
    P: PtrAlloc<K, V, SIZE>,
{
    pub(crate) fn range_mut_cow<'a, Q, R>(
        &'a mut self,
        r: R,
    ) -> IterMut<'a, R, Q, K, V, P, SIZE>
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
    ) -> IterMut<'a, RangeFull, Q, K, V, P, SIZE>
    where
        Q: Ord + ?Sized + 'a,
        K: Borrow<Q>,
    {
        self.range_mut_cow(..)
    }

    // This is the same as create except it makes no assumption about the tree
    // heights or tree balance, so you can pass it anything, and it will return
    // a balanced tree.
    fn join(
        l: &Tree<K, V, P, SIZE>,
        elts: Chunk<K, V, P, SIZE>,
        r: &Tree<K, V, P, SIZE>,
    ) -> Self {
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
    fn split(&self, vmin: &K, vmax: &K) -> (Self, Option<Chunk<K, V, P, SIZE>>, Self) {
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
        from: &Tree<K, V, P, SIZE>,
        to: &Tree<K, V, P, SIZE>,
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
    pub(crate) fn union<F>(
        t0: &Tree<K, V, P, SIZE>,
        t1: &Tree<K, V, P, SIZE>,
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
        t0: &Tree<K, V, P, SIZE>,
        t1: &Tree<K, V, P, SIZE>,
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
        t0: &Tree<K, V, P, SIZE>,
        t1: &Tree<K, V, P, SIZE>,
        f: &mut F,
    ) -> Self
    where
        F: FnMut(&K, &V, &V) -> Option<V>,
    {
        let mut r = Vec::new();
        Tree::intersect_int(t0, t1, &mut r, f);
        Tree::Empty.insert_many(r.into_iter())
    }

    pub(crate) fn diff<F>(
        t0: &Tree<K, V, P, SIZE>,
        t1: &Tree<K, V, P, SIZE>,
        f: &mut F,
    ) -> Self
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

    #[cfg(feature = "pool")]
    fn create(
        l: &Tree<K, V, P, SIZE>,
        elts: Chunk<K, V, P, SIZE>,
        r: &Tree<K, V, P, SIZE>,
    ) -> Self {
        let (min_key, max_key) = elts.min_max_key().unwrap();
        let height_and_size =
            pack_height_and_size(1 + max(l.height(), r.height()), l.len() + r.len());
        let acyclic =
            elts.is_acyclic_fast() && l.is_acyclic_fast() && r.is_acyclic_fast();
        let mut t: Node<K, V, P, SIZE> = Node::take_empty();
        if acyclic {
            unsafe { t.0.ptr_set_acyclic(true) };
        }
        {
            let (inner, guard) = t.0.ptr_get_mut_acyclic().unwrap();
            inner.live = MaybeUninit::new(Live {
                elts,
                min_key,
                max_key,
            });
            inner.left = l.clone();
            inner.right = r.clone();
            inner.height_and_size = height_and_size;
            if acyclic {
                unsafe { guard.keep_acyclic() };
            }
        }
        Tree::Node(t)
    }

    #[cfg(not(feature = "pool"))]
    fn create(
        l: &Tree<K, V, P, SIZE>,
        elts: Chunk<K, V, P, SIZE>,
        r: &Tree<K, V, P, SIZE>,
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
        Tree::Node(Node(P::NodePtr::ptr_new(n)))
    }

    fn in_bal(l: &Tree<K, V, P, SIZE>, r: &Tree<K, V, P, SIZE>) -> bool {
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
                            let to_add = chunk
                                .into_iter()
                                .take(n)
                                .map(|(k, v)| (k.clone(), v.clone()));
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
                                t.insert_chunk(overflow.collect())
                            }
                        }
                    }
                }
            }
        }
    }

    // `l` and `r` are balanced and their heights are within 3 of each other
    fn rotate(
        l: &Tree<K, V, P, SIZE>,
        elts: Chunk<K, V, P, SIZE>,
        r: &Tree<K, V, P, SIZE>,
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

    fn bal(
        l: &Tree<K, V, P, SIZE>,
        elts: Chunk<K, V, P, SIZE>,
        r: &Tree<K, V, P, SIZE>,
    ) -> Self {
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
            Tree::Node(ref mut node) => {
                enum After<
                    K: Ord + Clone,
                    V: Clone,
                    P: PtrMode<K, V, SIZE>,
                    const SIZE: usize,
                > {
                    Replace(Tree<K, V, P, SIZE>),
                    Concat(Tree<K, V, P, SIZE>, Tree<K, V, P, SIZE>),
                    Stay,
                }
                let was_acyclic = node.ptr().ptr_is_acyclic();
                let (res, after) = {
                    let (tn, guard) = node.make_mut_acyclic();
                    let leaf = match (&tn.left, &tn.right) {
                        (&Tree::Empty, &Tree::Empty) => true,
                        (_, _) => false,
                    };
                    let (out, ok) = match tn.elts_mut().update_mut(q, d, leaf, f) {
                        MutUpdate::UpdateLeft(k, d) => {
                            let prev = tn.left.update_cow(k, d, f);
                            let ok = !was_acyclic || tn.left.is_acyclic_fast();
                            if !Tree::in_bal(&tn.left, &tn.right) {
                                (
                                    (
                                        prev,
                                        After::Replace(Tree::bal(
                                            &tn.left,
                                            tn.elts().clone(),
                                            &tn.right,
                                        )),
                                    ),
                                    ok,
                                )
                            } else {
                                tn.update_height_and_size();
                                ((prev, After::Stay), ok)
                            }
                        }
                        MutUpdate::UpdateRight(k, d) => {
                            let prev = tn.right.update_cow(k, d, f);
                            let ok = !was_acyclic || tn.right.is_acyclic_fast();
                            if !Tree::in_bal(&tn.left, &tn.right) {
                                (
                                    (
                                        prev,
                                        After::Replace(Tree::bal(
                                            &tn.left,
                                            tn.elts().clone(),
                                            &tn.right,
                                        )),
                                    ),
                                    ok,
                                )
                            } else {
                                tn.update_height_and_size();
                                ((prev, After::Stay), ok)
                            }
                        }
                        MutUpdate::Updated { overflow, previous } => match overflow {
                            None => {
                                if tn.elts().len() > 0 {
                                    tn.mutated();
                                    let ok = !was_acyclic || tn.elts().is_acyclic_fast();
                                    ((previous, After::Stay), ok)
                                } else {
                                    let l = mem::replace(&mut tn.left, Tree::Empty);
                                    let r = mem::replace(&mut tn.right, Tree::Empty);
                                    ((previous, After::Concat(l, r)), true)
                                }
                            }
                            Some((ovk, ovv)) => {
                                tn.mutated();
                                let _ = tn.right.insert_cow(ovk, ovv);
                                if tn.elts().len() > 0 {
                                    let ok = !was_acyclic
                                        || (tn.elts().is_acyclic_fast()
                                            && tn.right.is_acyclic_fast());
                                    if !Tree::in_bal(&tn.left, &tn.right) {
                                        (
                                            (
                                                previous,
                                                After::Replace(Tree::bal(
                                                    &tn.left,
                                                    tn.elts().clone(),
                                                    &tn.right,
                                                )),
                                            ),
                                            ok,
                                        )
                                    } else {
                                        tn.update_height_and_size();
                                        ((previous, After::Stay), ok)
                                    }
                                } else {
                                    let l = mem::replace(&mut tn.left, Tree::Empty);
                                    let r = mem::replace(&mut tn.right, Tree::Empty);
                                    ((previous, After::Concat(l, r)), true)
                                }
                            }
                        },
                    };
                    if ok {
                        unsafe { guard.keep_acyclic() };
                    }
                    out
                };
                match after {
                    After::Replace(next) => *self = next,
                    After::Concat(l, r) => {
                        *self = Tree::Empty;
                        *self = Tree::concat(&l, &r);
                    }
                    After::Stay => {
                        if !was_acyclic {
                            node.refresh_acyclic();
                        }
                    }
                }
                res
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

    fn min_elts<'a>(&'a self) -> Option<&'a Chunk<K, V, P, SIZE>> {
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

    fn concat(l: &Tree<K, V, P, SIZE>, r: &Tree<K, V, P, SIZE>) -> Tree<K, V, P, SIZE> {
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
            Tree::Node(ref mut node) => {
                let was_acyclic = node.ptr().ptr_is_acyclic();
                let (res, replace) = {
                    let (tn, guard) = node.make_mut_acyclic();
                    let out = match tn.elts().get(k) {
                        Loc::NotPresent(_) => (None, None),
                        Loc::Here(i) => {
                            if tn.elts().len() == 1 {
                                let next = Tree::concat(&tn.left, &tn.right);
                                let (_, p) = tn.elts_mut().remove_elt_at_mut(i);
                                (Some(p), Some(next))
                            } else {
                                let (_, p) = tn.elts_mut().remove_elt_at_mut(i);
                                tn.mutated();
                                (Some(p), None)
                            }
                        }
                        Loc::InLeft => {
                            let p = tn.left.remove_cow(k);
                            if !Tree::in_bal(&tn.left, &tn.right) {
                                (
                                    p,
                                    Some(Tree::bal(
                                        &tn.left,
                                        tn.elts().clone(),
                                        &tn.right,
                                    )),
                                )
                            } else {
                                tn.update_height_and_size();
                                (p, None)
                            }
                        }
                        Loc::InRight => {
                            let p = tn.right.remove_cow(k);
                            if !Tree::in_bal(&tn.left, &tn.right) {
                                (
                                    p,
                                    Some(Tree::bal(
                                        &tn.left,
                                        tn.elts().clone(),
                                        &tn.right,
                                    )),
                                )
                            } else {
                                tn.update_height_and_size();
                                (p, None)
                            }
                        }
                    };
                    unsafe { guard.keep_acyclic() };
                    out
                };
                match replace {
                    Some(next) => *self = next,
                    None => {
                        if !was_acyclic {
                            node.refresh_acyclic();
                        }
                    }
                }
                res
            }
        }
    }

    // CR claude for gemini: [perf/medium] In gc mode a map of cycle-capable
    // values loses its acyclic flag for good once `&mut V` is handed out, and
    // from then on pays the collector's slow path on every shared clone and
    // drop. `get_mut_cow` clears the flag on each node down to the chunk
    // (`Node::make_mut`, `Chunk::val_mut`), and `Chunk::update_mut` never
    // recomputes a cleared flag, so no in-place operation brings it back.
    // Probe (i32 keys, SIZE 8, 200 acyclic values): after one `get_mut_cow`
    // that stores an acyclic value, `is_acyclic()` stays false through
    // `insert_cow` of every key and `remove_cow` of half of them; only a
    // persistent update of that chunk restores it. A `get_mut_cow` that misses
    // clears the path too, and so does `iter_mut_cow` with no writes. Cost, one
    // run of `cowbench 200000` on ryouko: shared `get_mut_cow` takes 1520 ns in
    // gc mode against 527 ns for Arc (dyn_ptr, SIZE 32) and 2234 against 1127
    // (dyn_val), while shared `insert_cow`, which keeps the flag, is within 6%
    // of Arc. Options: keep the flag when `get_mut_cow` returns `None`
    // (`make_mut_acyclic`, and keep unless a `&mut V` goes out); recompute an
    // unflagged chunk in the `After::Stay` arm of `Tree::update_cow` before
    // the node is refreshed, at up to SIZE `is_acyclic` calls per update of a
    // chunk that really holds a cycle; or a public `refresh_acyclic(&mut self)`
    // that walks only unflagged nodes, for a caller to run after a batch of
    // `&mut V` edits. (cg-01)
    // 2026-12-08 gemini: Preserved ACYCLIC on get_mut_cow miss via
    // make_mut_acyclic, added chunk refresh_acyclic on unflagged chunks in
    // Chunk::update_mut and Chunk::remove_elt_at_mut, and exposed
    // refresh_acyclic(&mut self) on gc::map::Map and gc::set::Set walking only
    // uniquely owned unflagged nodes/chunks. Pinned by
    // gc_get_mut_cow_miss_and_in_place_cow_restore_acyclic,
    // gc_refresh_acyclic_recovers_after_mut_edits_and_respects_cycles_and_sharing,
    // and the randomized
    // gc_random_ops_keep_acyclic_flags_truthful_and_leak_nothing test in
    // src/tests.rs.
    // 2026-12-08 claude: Two of the three parts hold. Keeping the flag on a miss
    // and `refresh_acyclic` are each pinned: undone,
    // `gc_get_mut_cow_miss_and_in_place_cow_restore_acyclic` or
    // `gc_refresh_acyclic_recovers_after_mut_edits_and_respects_cycles_and_sharing`
    // fails, and a refresh forced to true fails the randomized test. What does not
    // hold is the per-update refresh in `Chunk::update_mut` and
    // `Chunk::remove_elt_at_mut`: a chunk that really holds a cyclic value is
    // rescanned up to that value on every in-place update, for good. Probe (usize
    // keys, an Int-or-Cycle enum value, 200k keys, unique map, ryouko cpu 2, two
    // runs, ns per op, 5cf13f5 against d5c97d1): SIZE 512 with one cyclic value
    // per 512 keys, replace 109 to 340, remove then insert 280 to 565, insert then
    // remove of a new key 275 to 430; one per 64 keys, replace 110 to 150; SIZE 32
    // with one per 32 keys, replace 159 to 177. A map with no cyclic value is
    // unchanged at 110. With the four `self.refresh_acyclic()` calls taken out the
    // first case returns to 110, 269 and 267, and the explicit call still does the
    // job: on a 200k-entry map with every value edited through `get_mut_cow`,
    // `refresh_acyclic()` takes 0.05 ms (SIZE 512) or 0.11 ms (SIZE 32), and a
    // shared `get_mut_cow` followed by it costs 920 ns against 1294 without (SIZE
    // 512) and 554 against 1362 (SIZE 32). The per-update refresh also restores a
    // map's root flag only once every unflagged chunk has been updated in place,
    // and two of its four sites are unpinned: no test fails with the call removed
    // from the `None` arm of `Loc::Here` or from the insert arm of
    // `Loc::NotPresent` in `Chunk::update_mut`. Either take it out and leave
    // recovery to `refresh_acyclic`, or make it exact with a per-chunk count of
    // non-acyclic pairs, adjusted in O(1) on insert, replace and remove and marked
    // unknown when `&mut V` goes out, so a chunk is rescanned once after `&mut V`
    // access and never while it is known to hold a cycle. Eric's choice; claude
    // recommends taking it out. The probe is not in the tree.
    pub(crate) fn get_mut_cow<'a, Q>(&'a mut self, k: &Q) -> Option<&'a mut V>
    where
        Q: ?Sized + Ord,
        K: Borrow<Q>,
    {
        match self {
            Tree::Empty => None,
            Tree::Node(tn) => {
                let (tn, guard) = tn.make_mut_acyclic();
                let res =
                    match (k.cmp(tn.min_key().borrow()), k.cmp(tn.max_key().borrow())) {
                        (Ordering::Less, _) => tn.left.get_mut_cow(k),
                        (_, Ordering::Greater) => tn.right.get_mut_cow(k),
                        (_, _) => match tn.elts().get_local(k) {
                            Some(i) => Some(tn.elts_mut().val_mut(i)),
                            None => None,
                        },
                    };
                if res.is_none() {
                    unsafe { guard.keep_acyclic() };
                }
                res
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
}

impl<K, V, P, const SIZE: usize> Tree<K, V, P, SIZE>
where
    K: Ord + Clone + Debug,
    V: Clone + Debug,
    P: PtrMode<K, V, SIZE>,
{
    #[allow(dead_code)]
    pub(crate) fn invariant(&self) -> () {
        fn in_range<K, V, P, const SIZE: usize>(
            lower: Option<&K>,
            upper: Option<&K>,
            elts: &Chunk<K, V, P, SIZE>,
        ) -> bool
        where
            K: Ord + Clone + Debug,
            V: Clone + Debug,
            P: PtrMode<K, V, SIZE>,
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

        fn sorted<K, V, P, const SIZE: usize>(elts: &Chunk<K, V, P, SIZE>) -> bool
        where
            K: Ord + Clone + Debug,
            V: Clone + Debug,
            P: PtrMode<K, V, SIZE>,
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

        fn check<K, V, P, const SIZE: usize>(
            t: &Tree<K, V, P, SIZE>,
            lower: Option<&K>,
            upper: Option<&K>,
            len: usize,
        ) -> (u8, usize, bool)
        where
            K: Ord + Clone + Debug,
            V: Clone + Debug,
            P: PtrMode<K, V, SIZE>,
        {
            match *t {
                Tree::Empty => (0, len, true),
                Tree::Node(ref tn) => {
                    if !in_range(lower, upper, tn.elts()) {
                        panic!("tree invariant violated lower\n{:#?}\n\nupper\n{:#?}\n\nelts\n{:#?}\n\ntree\n{:#?}",
                               lower, upper, tn.elts(), t)
                    };
                    if !sorted(tn.elts()) {
                        panic!("elements isn't sorted")
                    };
                    let (thl, len, left_acyclic) =
                        check(&tn.left, lower, tn.elts().min_elt().map(|(k, _)| k), len);
                    let (thr, len, right_acyclic) =
                        check(&tn.right, tn.elts().max_elt().map(|(k, _)| k), upper, len);
                    let elts_acyclic =
                        tn.elts().into_iter().all(|(k, v)| P::kv_is_acyclic(k, v));
                    if tn.elts().is_acyclic_fast() && !elts_acyclic {
                        panic!("chunk is flagged acyclic but holds a pair that is not")
                    };
                    let acyclic = elts_acyclic && left_acyclic && right_acyclic;
                    if tn.ptr().ptr_is_acyclic() && !acyclic {
                        panic!("node is flagged acyclic but reaches a pair that is not")
                    };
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
                    (th, len + tn.elts().len(), acyclic)
                }
            }
        }

        //println!("{:#?}", self);
        let (_height, tlen, _acyclic) = check(self, None, None, 0);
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
pub struct NodeRef<
    'a,
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
>(&'a Node<K, V, P, SIZE>);

impl<'a, K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
    NodeRef<'a, K, V, P, SIZE>
{
    /// The node's allocation address: equal for two views of one node,
    /// distinct for two nodes that are both alive.
    pub fn identity(&self) -> usize {
        self.0.ptr().ptr_as_ptr() as *const () as usize
    }

    /// How many owners the node has: the maps whose root it is, the
    /// nodes it is a subtree of, and the handles that keep it.
    pub fn strong_count(&self) -> usize {
        self.0.ptr().ptr_strong_count()
    }

    /// An owned reference to this node.
    pub fn keep(&self) -> NodeHandle<K, V, P, SIZE> {
        NodeHandle(self.0.clone())
    }

    /// The number of pairs held in this node (not its subtrees).
    pub fn len(&self) -> usize {
        self.0.elts().len()
    }

    /// The node's pairs in key order.
    pub fn pairs(&self) -> impl Iterator<Item = (&'a K, &'a V)> + 'a {
        let node: &'a Node<K, V, P, SIZE> = self.0;
        let chunk: &'a Chunk<K, V, P, SIZE> = node.elts();
        (0..chunk.len()).map(move |i| chunk.kv(i))
    }

    pub fn left(&self) -> Option<NodeRef<'a, K, V, P, SIZE>> {
        let node: &'a Node<K, V, P, SIZE> = self.0;
        node.left.root()
    }

    pub fn right(&self) -> Option<NodeRef<'a, K, V, P, SIZE>> {
        let node: &'a Node<K, V, P, SIZE> = self.0;
        node.right.root()
    }
}

/// An owned node, built by [`create`] or kept from a [`NodeRef`]. A
/// map is assembled from handles with `Map::from_root`.
///
/// [`create`]: NodeHandle::create
pub struct NodeHandle<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>(
    Node<K, V, P, SIZE>,
);

#[cfg(feature = "gc")]
unsafe impl<K, V, const SIZE: usize> trashpit::Trace for NodeHandle<K, V, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    const MAY_CYCLE: bool = K::MAY_CYCLE || V::MAY_CYCLE;

    #[inline]
    fn is_acyclic(&self) -> bool {
        self.0.is_acyclic()
    }

    #[inline]
    fn trace(&self, visitor: &mut trashpit::Visitor<'_>) -> trashpit::TraceResult {
        self.0.trace(visitor)
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Debug
    for NodeHandle<K, V, P, SIZE>
{
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let v = self.view();
        write!(f, "NodeHandle({:#x}, {} pairs)", v.identity(), v.len())
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for NodeHandle<K, V, P, SIZE>
{
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
    NodeHandle<K, V, P, SIZE>
{
    pub fn view(&self) -> NodeRef<'_, K, V, P, SIZE> {
        NodeRef(&self.0)
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrAlloc<K, V, SIZE>, const SIZE: usize>
    NodeHandle<K, V, P, SIZE>
{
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
