use crate::{avl::NodeInner, chunk::ChunkInner};
use alloc::{rc, sync};
use core::ops::Deref;
#[cfg(feature = "pool")]
use poolshark::{location_id, LocationId};

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::ArcMode {}
    impl Sealed for super::RcMode {}
    #[cfg(feature = "gc")]
    impl Sealed for super::GcMode {}
}

/// Marker type for atomically reference-counted (`Arc`) maps and sets.
#[derive(Clone, Copy, Debug)]
pub struct ArcMode;

/// Marker type for single-threaded reference-counted (`Rc`) maps and sets.
#[derive(Clone, Copy, Debug)]
pub struct RcMode;

/// Marker type for cycle-collected (`trashpit::Gc`) maps and sets.
#[cfg(feature = "gc")]
#[derive(Clone, Copy, Debug)]
pub struct GcMode;

/// Guard returned by acyclic-preserving mutable borrows on [`PtrMode`].
pub trait AcyclicGuardToken: Sized {
    /// Disarm the guard, preserving the allocation's `ACYCLIC` flag.
    fn keep_acyclic(self);
}

impl AcyclicGuardToken for () {
    #[inline(always)]
    fn keep_acyclic(self) {}
}

#[cfg(feature = "gc")]
impl AcyclicGuardToken for trashpit::AcyclicGuard {
    #[inline(always)]
    fn keep_acyclic(self) {
        trashpit::AcyclicGuard::keep_acyclic(self);
    }
}

// CR claude for gemini: [structure/low] Every pointer operation is declared
// twice, once as `chunk_*` and once as `node_*`, and the `ArcMode` and `RcMode`
// impls are the same text with `sync::Arc` swapped for `rc::Rc`: about 200 of
// this file's 480 lines. One trait over the pointer itself (`get_mut`,
// `is_acyclic`, `set_acyclic`, `refresh_acyclic`, `get_mut_acyclic`, with
// `new`, `make_mut` and `make_mut_acyclic` in an allocating half as now),
// implemented once each for `Arc<T>`, `Rc<T>` and `Gc<T>`, would leave
// `PtrMode` with its two pointer types, the node-only count and weak
// operations, and the pool locations. (cg-03)
/// Sealed storage-pointer abstraction over `Arc`, `Rc`, and (with `gc`)
/// `trashpit::Gc`.
///
/// Kept free of `Send`/`Sync` bounds on `GcMode` so recursive value types
/// containing `gc::map::Map` or `gc::set::Set` can check `Trace`, `Send`, and
/// `Sync` without cyclic trait-solver overflow. Allocation and COW mutation
/// methods additionally require [`PtrAlloc`].
pub trait PtrMode<K: Ord + Clone, V: Clone, const SIZE: usize>:
    sealed::Sealed + Copy + Sized + 'static
{
    type ChunkPtr: Deref<Target = ChunkInner<K, V, SIZE>> + Clone;
    type NodePtr: Deref<Target = NodeInner<K, V, Self, SIZE>> + Clone;
    type WeakNodePtr: Clone;
    type AcyclicGuard: AcyclicGuardToken;

    #[cfg(feature = "pool")]
    const CHUNK_POOL_LOC: LocationId;
    #[cfg(feature = "pool")]
    const NODE_POOL_LOC: LocationId;

    fn chunk_get_mut(p: &mut Self::ChunkPtr) -> Option<&mut ChunkInner<K, V, SIZE>>;

    #[inline(always)]
    fn chunk_is_acyclic(_p: &Self::ChunkPtr) -> bool {
        true
    }

    #[inline(always)]
    fn kv_is_acyclic(_k: &K, _v: &V) -> bool {
        true
    }

    /// # Safety
    /// If `acyclic` is `true`, the chunk must not currently be able to
    /// transitively reach any cooperative cycle-collected lock.
    #[inline(always)]
    unsafe fn chunk_set_acyclic(_p: &mut Self::ChunkPtr, _acyclic: bool) {}

    #[inline(always)]
    fn chunk_refresh_acyclic(_p: &mut Self::ChunkPtr) {}

    /// # Safety
    /// The returned guard must be dropped or passed to `keep_acyclic` before `p`
    /// is dropped, cloned, or shared; `keep_acyclic` requires the mutated chunk
    /// to remain acyclic if it was acyclic.
    unsafe fn chunk_get_mut_acyclic(
        p: &mut Self::ChunkPtr,
    ) -> Option<(&mut ChunkInner<K, V, SIZE>, Self::AcyclicGuard)>;

    fn node_get_mut(p: &mut Self::NodePtr) -> Option<&mut NodeInner<K, V, Self, SIZE>>;
    fn node_as_ptr(p: &Self::NodePtr) -> *const NodeInner<K, V, Self, SIZE>;
    fn node_strong_count(p: &Self::NodePtr) -> usize;
    fn node_weak_count(p: &Self::NodePtr) -> usize;
    fn node_downgrade(p: &Self::NodePtr) -> Self::WeakNodePtr;
    fn node_upgrade(w: &Self::WeakNodePtr) -> Option<Self::NodePtr>;

    #[inline(always)]
    fn node_is_acyclic(_p: &Self::NodePtr) -> bool {
        true
    }

    /// # Safety
    /// If `acyclic` is `true`, the node must not currently be able to
    /// transitively reach any cooperative cycle-collected lock.
    #[inline(always)]
    unsafe fn node_set_acyclic(_p: &mut Self::NodePtr, _acyclic: bool) {}

    #[inline(always)]
    fn node_refresh_acyclic(_p: &mut Self::NodePtr) {}

    /// # Safety
    /// Same contract as [`PtrMode::chunk_get_mut_acyclic`].
    unsafe fn node_get_mut_acyclic(
        p: &mut Self::NodePtr,
    ) -> Option<(&mut NodeInner<K, V, Self, SIZE>, Self::AcyclicGuard)>;
}

/// Sealed allocation capability for [`PtrMode`].
///
/// For `ArcMode` and `RcMode` this adds no bounds beyond [`PtrMode`]; for
/// `GcMode` it enforces `K: Send + Sync, V: Send + Sync` as required by
/// `trashpit::Gc::new`.
pub trait PtrAlloc<K: Ord + Clone, V: Clone, const SIZE: usize>:
    PtrMode<K, V, SIZE>
{
    fn new_chunk(v: ChunkInner<K, V, SIZE>) -> Self::ChunkPtr;
    fn chunk_make_mut(p: &mut Self::ChunkPtr) -> &mut ChunkInner<K, V, SIZE>;
    fn new_node(v: NodeInner<K, V, Self, SIZE>) -> Self::NodePtr;
    fn node_make_mut(p: &mut Self::NodePtr) -> &mut NodeInner<K, V, Self, SIZE>;

    /// # Safety
    /// Same contract as [`PtrMode::chunk_get_mut_acyclic`].
    unsafe fn chunk_make_mut_acyclic(
        p: &mut Self::ChunkPtr,
    ) -> (&mut ChunkInner<K, V, SIZE>, Self::AcyclicGuard);

    /// # Safety
    /// Same contract as [`PtrMode::node_get_mut_acyclic`].
    unsafe fn node_make_mut_acyclic(
        p: &mut Self::NodePtr,
    ) -> (&mut NodeInner<K, V, Self, SIZE>, Self::AcyclicGuard);
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> PtrMode<K, V, SIZE> for ArcMode {
    type ChunkPtr = sync::Arc<ChunkInner<K, V, SIZE>>;
    type NodePtr = sync::Arc<NodeInner<K, V, Self, SIZE>>;
    type WeakNodePtr = sync::Weak<NodeInner<K, V, Self, SIZE>>;
    type AcyclicGuard = ();

    #[cfg(feature = "pool")]
    const CHUNK_POOL_LOC: LocationId = location_id!();
    #[cfg(feature = "pool")]
    const NODE_POOL_LOC: LocationId = location_id!();

    #[inline]
    fn chunk_get_mut(p: &mut Self::ChunkPtr) -> Option<&mut ChunkInner<K, V, SIZE>> {
        sync::Arc::get_mut(p)
    }

    #[inline]
    unsafe fn chunk_get_mut_acyclic(
        p: &mut Self::ChunkPtr,
    ) -> Option<(&mut ChunkInner<K, V, SIZE>, ())> {
        sync::Arc::get_mut(p).map(|inner| (inner, ()))
    }

    #[inline]
    fn node_get_mut(p: &mut Self::NodePtr) -> Option<&mut NodeInner<K, V, Self, SIZE>> {
        sync::Arc::get_mut(p)
    }

    #[inline]
    unsafe fn node_get_mut_acyclic(
        p: &mut Self::NodePtr,
    ) -> Option<(&mut NodeInner<K, V, Self, SIZE>, ())> {
        sync::Arc::get_mut(p).map(|inner| (inner, ()))
    }

    #[inline]
    fn node_as_ptr(p: &Self::NodePtr) -> *const NodeInner<K, V, Self, SIZE> {
        sync::Arc::as_ptr(p)
    }

    #[inline]
    fn node_strong_count(p: &Self::NodePtr) -> usize {
        sync::Arc::strong_count(p)
    }

    #[inline]
    fn node_weak_count(p: &Self::NodePtr) -> usize {
        sync::Arc::weak_count(p)
    }

    #[inline]
    fn node_downgrade(p: &Self::NodePtr) -> Self::WeakNodePtr {
        sync::Arc::downgrade(p)
    }

    #[inline]
    fn node_upgrade(w: &Self::WeakNodePtr) -> Option<Self::NodePtr> {
        sync::Weak::upgrade(w)
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> PtrAlloc<K, V, SIZE> for ArcMode {
    #[inline]
    fn new_chunk(v: ChunkInner<K, V, SIZE>) -> Self::ChunkPtr {
        sync::Arc::new(v)
    }

    #[inline]
    fn chunk_make_mut(p: &mut Self::ChunkPtr) -> &mut ChunkInner<K, V, SIZE> {
        sync::Arc::make_mut(p)
    }

    #[inline]
    fn new_node(v: NodeInner<K, V, Self, SIZE>) -> Self::NodePtr {
        sync::Arc::new(v)
    }

    #[inline]
    fn node_make_mut(p: &mut Self::NodePtr) -> &mut NodeInner<K, V, Self, SIZE> {
        sync::Arc::make_mut(p)
    }

    #[inline]
    unsafe fn chunk_make_mut_acyclic(
        p: &mut Self::ChunkPtr,
    ) -> (&mut ChunkInner<K, V, SIZE>, ()) {
        (sync::Arc::make_mut(p), ())
    }

    #[inline]
    unsafe fn node_make_mut_acyclic(
        p: &mut Self::NodePtr,
    ) -> (&mut NodeInner<K, V, Self, SIZE>, ()) {
        (sync::Arc::make_mut(p), ())
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> PtrMode<K, V, SIZE> for RcMode {
    type ChunkPtr = rc::Rc<ChunkInner<K, V, SIZE>>;
    type NodePtr = rc::Rc<NodeInner<K, V, Self, SIZE>>;
    type WeakNodePtr = rc::Weak<NodeInner<K, V, Self, SIZE>>;
    type AcyclicGuard = ();

    #[cfg(feature = "pool")]
    const CHUNK_POOL_LOC: LocationId = location_id!();
    #[cfg(feature = "pool")]
    const NODE_POOL_LOC: LocationId = location_id!();

    #[inline]
    fn chunk_get_mut(p: &mut Self::ChunkPtr) -> Option<&mut ChunkInner<K, V, SIZE>> {
        rc::Rc::get_mut(p)
    }

    #[inline]
    unsafe fn chunk_get_mut_acyclic(
        p: &mut Self::ChunkPtr,
    ) -> Option<(&mut ChunkInner<K, V, SIZE>, ())> {
        rc::Rc::get_mut(p).map(|inner| (inner, ()))
    }

    #[inline]
    fn node_get_mut(p: &mut Self::NodePtr) -> Option<&mut NodeInner<K, V, Self, SIZE>> {
        rc::Rc::get_mut(p)
    }

    #[inline]
    unsafe fn node_get_mut_acyclic(
        p: &mut Self::NodePtr,
    ) -> Option<(&mut NodeInner<K, V, Self, SIZE>, ())> {
        rc::Rc::get_mut(p).map(|inner| (inner, ()))
    }

    #[inline]
    fn node_as_ptr(p: &Self::NodePtr) -> *const NodeInner<K, V, Self, SIZE> {
        rc::Rc::as_ptr(p)
    }

    #[inline]
    fn node_strong_count(p: &Self::NodePtr) -> usize {
        rc::Rc::strong_count(p)
    }

    #[inline]
    fn node_weak_count(p: &Self::NodePtr) -> usize {
        rc::Rc::weak_count(p)
    }

    #[inline]
    fn node_downgrade(p: &Self::NodePtr) -> Self::WeakNodePtr {
        rc::Rc::downgrade(p)
    }

    #[inline]
    fn node_upgrade(w: &Self::WeakNodePtr) -> Option<Self::NodePtr> {
        rc::Weak::upgrade(w)
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> PtrAlloc<K, V, SIZE> for RcMode {
    #[inline]
    fn new_chunk(v: ChunkInner<K, V, SIZE>) -> Self::ChunkPtr {
        rc::Rc::new(v)
    }

    #[inline]
    fn chunk_make_mut(p: &mut Self::ChunkPtr) -> &mut ChunkInner<K, V, SIZE> {
        rc::Rc::make_mut(p)
    }

    #[inline]
    fn new_node(v: NodeInner<K, V, Self, SIZE>) -> Self::NodePtr {
        rc::Rc::new(v)
    }

    #[inline]
    fn node_make_mut(p: &mut Self::NodePtr) -> &mut NodeInner<K, V, Self, SIZE> {
        rc::Rc::make_mut(p)
    }

    #[inline]
    unsafe fn chunk_make_mut_acyclic(
        p: &mut Self::ChunkPtr,
    ) -> (&mut ChunkInner<K, V, SIZE>, ()) {
        (rc::Rc::make_mut(p), ())
    }

    #[inline]
    unsafe fn node_make_mut_acyclic(
        p: &mut Self::NodePtr,
    ) -> (&mut NodeInner<K, V, Self, SIZE>, ()) {
        (rc::Rc::make_mut(p), ())
    }
}

#[cfg(feature = "gc")]
impl<K, V, const SIZE: usize> PtrMode<K, V, SIZE> for GcMode
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    type ChunkPtr = trashpit::Gc<ChunkInner<K, V, SIZE>>;
    type NodePtr = trashpit::Gc<NodeInner<K, V, Self, SIZE>>;
    type WeakNodePtr = trashpit::WeakGc<NodeInner<K, V, Self, SIZE>>;
    type AcyclicGuard = trashpit::AcyclicGuard;

    #[cfg(feature = "pool")]
    const CHUNK_POOL_LOC: LocationId = location_id!();
    #[cfg(feature = "pool")]
    const NODE_POOL_LOC: LocationId = location_id!();

    #[inline]
    fn chunk_get_mut(p: &mut Self::ChunkPtr) -> Option<&mut ChunkInner<K, V, SIZE>> {
        trashpit::Gc::get_mut(p)
    }

    #[inline]
    fn chunk_is_acyclic(p: &Self::ChunkPtr) -> bool {
        trashpit::Gc::is_acyclic(p)
    }

    #[inline]
    fn kv_is_acyclic(k: &K, v: &V) -> bool {
        k.is_acyclic() && v.is_acyclic()
    }

    #[inline]
    unsafe fn chunk_set_acyclic(p: &mut Self::ChunkPtr, acyclic: bool) {
        trashpit::Gc::set_acyclic(p, acyclic);
    }

    #[inline]
    fn chunk_refresh_acyclic(p: &mut Self::ChunkPtr) {
        trashpit::Gc::refresh_acyclic(p);
    }

    #[inline]
    unsafe fn chunk_get_mut_acyclic(
        p: &mut Self::ChunkPtr,
    ) -> Option<(&mut ChunkInner<K, V, SIZE>, trashpit::AcyclicGuard)> {
        trashpit::Gc::get_mut_acyclic(p)
    }

    #[inline]
    fn node_get_mut(p: &mut Self::NodePtr) -> Option<&mut NodeInner<K, V, Self, SIZE>> {
        trashpit::Gc::get_mut(p)
    }

    #[inline]
    fn node_as_ptr(p: &Self::NodePtr) -> *const NodeInner<K, V, Self, SIZE> {
        trashpit::Gc::as_ptr(p)
    }

    #[inline]
    fn node_strong_count(p: &Self::NodePtr) -> usize {
        trashpit::Gc::strong_count(p)
    }

    #[inline]
    fn node_weak_count(p: &Self::NodePtr) -> usize {
        trashpit::Gc::weak_count(p)
    }

    #[inline]
    fn node_downgrade(p: &Self::NodePtr) -> Self::WeakNodePtr {
        trashpit::Gc::downgrade(p)
    }

    #[inline]
    fn node_upgrade(w: &Self::WeakNodePtr) -> Option<Self::NodePtr> {
        trashpit::WeakGc::upgrade(w)
    }

    #[inline]
    fn node_is_acyclic(p: &Self::NodePtr) -> bool {
        trashpit::Gc::is_acyclic(p)
    }

    #[inline]
    unsafe fn node_set_acyclic(p: &mut Self::NodePtr, acyclic: bool) {
        trashpit::Gc::set_acyclic(p, acyclic);
    }

    #[inline]
    fn node_refresh_acyclic(p: &mut Self::NodePtr) {
        trashpit::Gc::refresh_acyclic(p);
    }

    #[inline]
    unsafe fn node_get_mut_acyclic(
        p: &mut Self::NodePtr,
    ) -> Option<(&mut NodeInner<K, V, Self, SIZE>, trashpit::AcyclicGuard)> {
        trashpit::Gc::get_mut_acyclic(p)
    }
}

#[cfg(feature = "gc")]
impl<K, V, const SIZE: usize> PtrAlloc<K, V, SIZE> for GcMode
where
    K: Ord + Clone + trashpit::Trace + Send + Sync + 'static,
    V: Clone + trashpit::Trace + Send + Sync + 'static,
{
    #[inline]
    fn new_chunk(v: ChunkInner<K, V, SIZE>) -> Self::ChunkPtr {
        trashpit::Gc::new(v)
    }

    #[inline]
    fn chunk_make_mut(p: &mut Self::ChunkPtr) -> &mut ChunkInner<K, V, SIZE> {
        trashpit::Gc::make_mut(p)
    }

    #[inline]
    fn new_node(v: NodeInner<K, V, Self, SIZE>) -> Self::NodePtr {
        trashpit::Gc::new(v)
    }

    #[inline]
    fn node_make_mut(p: &mut Self::NodePtr) -> &mut NodeInner<K, V, Self, SIZE> {
        trashpit::Gc::make_mut(p)
    }

    #[inline]
    unsafe fn chunk_make_mut_acyclic(
        p: &mut Self::ChunkPtr,
    ) -> (&mut ChunkInner<K, V, SIZE>, trashpit::AcyclicGuard) {
        trashpit::Gc::make_mut_acyclic(p)
    }

    #[inline]
    unsafe fn node_make_mut_acyclic(
        p: &mut Self::NodePtr,
    ) -> (&mut NodeInner<K, V, Self, SIZE>, trashpit::AcyclicGuard) {
        trashpit::Gc::make_mut_acyclic(p)
    }
}
