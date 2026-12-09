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
    impl<T> Sealed for alloc::sync::Arc<T> {}
    impl<T> Sealed for alloc::rc::Rc<T> {}
    #[cfg(feature = "gc")]
    impl<T: trashpit::Trace + 'static> Sealed for trashpit::Gc<T> {}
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

/// Guard returned by acyclic-preserving mutable borrows on [`SharedPtr`].
pub trait AcyclicGuardToken: Sized {
    /// Disarm the guard, preserving the allocation's `ACYCLIC` flag.
    ///
    /// # Safety
    /// If the allocation was flagged acyclic when borrowed, it must still be
    /// unable to transitively reach any cooperative cycle-collected lock.
    unsafe fn keep_acyclic(self);
}

impl AcyclicGuardToken for () {
    #[inline(always)]
    unsafe fn keep_acyclic(self) {}
}

#[cfg(feature = "gc")]
impl AcyclicGuardToken for trashpit::AcyclicGuard<'_> {
    #[inline(always)]
    unsafe fn keep_acyclic(self) {
        trashpit::AcyclicGuard::keep_acyclic(self);
    }
}

/// Sealed pointer operations shared by `Arc<T>`, `Rc<T>`, and (with `gc`)
/// `trashpit::Gc<T>`.
pub trait SharedPtr<T>: sealed::Sealed + Deref<Target = T> + Clone {
    type Weak: Clone;
    type AcyclicGuard<'a>: AcyclicGuardToken
    where
        Self: 'a;

    fn ptr_get_mut(&mut self) -> Option<&mut T>;
    fn ptr_as_ptr(&self) -> *const T;
    fn ptr_strong_count(&self) -> usize;
    fn ptr_weak_count(&self) -> usize;
    fn ptr_downgrade(&self) -> Self::Weak;
    fn ptr_upgrade(w: &Self::Weak) -> Option<Self>;

    #[inline(always)]
    fn ptr_is_acyclic(&self) -> bool {
        true
    }

    /// # Safety
    /// If `acyclic` is `true`, the allocation must not currently be able to
    /// transitively reach any cooperative cycle-collected lock.
    #[inline(always)]
    unsafe fn ptr_set_acyclic(&mut self, _acyclic: bool) {}

    #[inline(always)]
    fn ptr_refresh_acyclic(&mut self) {}

    fn ptr_get_mut_acyclic(&mut self) -> Option<(&mut T, Self::AcyclicGuard<'_>)>;
}

/// Sealed allocation and copy-on-write capability for [`SharedPtr`].
pub trait SharedPtrAlloc<T: Clone>: SharedPtr<T> {
    fn ptr_new(v: T) -> Self;
    fn ptr_make_mut(&mut self) -> &mut T;
    fn ptr_make_mut_acyclic(&mut self) -> (&mut T, Self::AcyclicGuard<'_>);
}

impl<T> SharedPtr<T> for sync::Arc<T> {
    type Weak = sync::Weak<T>;
    type AcyclicGuard<'a>
        = ()
    where
        Self: 'a;

    #[inline]
    fn ptr_get_mut(&mut self) -> Option<&mut T> {
        sync::Arc::get_mut(self)
    }

    #[inline]
    fn ptr_as_ptr(&self) -> *const T {
        sync::Arc::as_ptr(self)
    }

    #[inline]
    fn ptr_strong_count(&self) -> usize {
        sync::Arc::strong_count(self)
    }

    #[inline]
    fn ptr_weak_count(&self) -> usize {
        sync::Arc::weak_count(self)
    }

    #[inline]
    fn ptr_downgrade(&self) -> Self::Weak {
        sync::Arc::downgrade(self)
    }

    #[inline]
    fn ptr_upgrade(w: &Self::Weak) -> Option<Self> {
        sync::Weak::upgrade(w)
    }

    #[inline]
    fn ptr_get_mut_acyclic(&mut self) -> Option<(&mut T, ())> {
        sync::Arc::get_mut(self).map(|inner| (inner, ()))
    }
}

impl<T: Clone> SharedPtrAlloc<T> for sync::Arc<T> {
    #[inline]
    fn ptr_new(v: T) -> Self {
        sync::Arc::new(v)
    }

    #[inline]
    fn ptr_make_mut(&mut self) -> &mut T {
        sync::Arc::make_mut(self)
    }

    #[inline]
    fn ptr_make_mut_acyclic(&mut self) -> (&mut T, ()) {
        (sync::Arc::make_mut(self), ())
    }
}

impl<T> SharedPtr<T> for rc::Rc<T> {
    type Weak = rc::Weak<T>;
    type AcyclicGuard<'a>
        = ()
    where
        Self: 'a;

    #[inline]
    fn ptr_get_mut(&mut self) -> Option<&mut T> {
        rc::Rc::get_mut(self)
    }

    #[inline]
    fn ptr_as_ptr(&self) -> *const T {
        rc::Rc::as_ptr(self)
    }

    #[inline]
    fn ptr_strong_count(&self) -> usize {
        rc::Rc::strong_count(self)
    }

    #[inline]
    fn ptr_weak_count(&self) -> usize {
        rc::Rc::weak_count(self)
    }

    #[inline]
    fn ptr_downgrade(&self) -> Self::Weak {
        rc::Rc::downgrade(self)
    }

    #[inline]
    fn ptr_upgrade(w: &Self::Weak) -> Option<Self> {
        rc::Weak::upgrade(w)
    }

    #[inline]
    fn ptr_get_mut_acyclic(&mut self) -> Option<(&mut T, ())> {
        rc::Rc::get_mut(self).map(|inner| (inner, ()))
    }
}

impl<T: Clone> SharedPtrAlloc<T> for rc::Rc<T> {
    #[inline]
    fn ptr_new(v: T) -> Self {
        rc::Rc::new(v)
    }

    #[inline]
    fn ptr_make_mut(&mut self) -> &mut T {
        rc::Rc::make_mut(self)
    }

    #[inline]
    fn ptr_make_mut_acyclic(&mut self) -> (&mut T, ()) {
        (rc::Rc::make_mut(self), ())
    }
}

#[cfg(feature = "gc")]
impl<T: trashpit::Trace + 'static> SharedPtr<T> for trashpit::Gc<T> {
    type Weak = trashpit::WeakGc<T>;
    type AcyclicGuard<'a>
        = trashpit::AcyclicGuard<'a>
    where
        Self: 'a;

    #[inline]
    fn ptr_get_mut(&mut self) -> Option<&mut T> {
        trashpit::Gc::get_mut(self)
    }

    #[inline]
    fn ptr_as_ptr(&self) -> *const T {
        trashpit::Gc::as_ptr(self)
    }

    #[inline]
    fn ptr_strong_count(&self) -> usize {
        trashpit::Gc::strong_count(self)
    }

    #[inline]
    fn ptr_weak_count(&self) -> usize {
        trashpit::Gc::weak_count(self)
    }

    #[inline]
    fn ptr_downgrade(&self) -> Self::Weak {
        trashpit::Gc::downgrade(self)
    }

    #[inline]
    fn ptr_upgrade(w: &Self::Weak) -> Option<Self> {
        trashpit::WeakGc::upgrade(w)
    }

    #[inline]
    fn ptr_is_acyclic(&self) -> bool {
        trashpit::Gc::is_acyclic(self)
    }

    #[inline]
    unsafe fn ptr_set_acyclic(&mut self, acyclic: bool) {
        trashpit::Gc::set_acyclic(self, acyclic);
    }

    #[inline]
    fn ptr_refresh_acyclic(&mut self) {
        trashpit::Gc::refresh_acyclic(self);
    }

    #[inline]
    fn ptr_get_mut_acyclic(&mut self) -> Option<(&mut T, trashpit::AcyclicGuard<'_>)> {
        trashpit::Gc::get_mut_acyclic(self)
    }
}

#[cfg(feature = "gc")]
impl<T: trashpit::Trace + Clone + Send + Sync + 'static> SharedPtrAlloc<T>
    for trashpit::Gc<T>
{
    #[inline]
    fn ptr_new(v: T) -> Self {
        trashpit::Gc::new(v)
    }

    #[inline]
    fn ptr_make_mut(&mut self) -> &mut T {
        trashpit::Gc::make_mut(self)
    }

    #[inline]
    fn ptr_make_mut_acyclic(&mut self) -> (&mut T, trashpit::AcyclicGuard<'_>) {
        trashpit::Gc::make_mut_acyclic(self)
    }
}

// XCR claude for gemini: [structure/low] Every pointer operation is declared
// twice, once as `chunk_*` and once as `node_*`, and the `ArcMode` and `RcMode`
// impls are the same text with `sync::Arc` swapped for `rc::Rc`: about 200 of
// this file's 480 lines. One trait over the pointer itself (`get_mut`,
// `is_acyclic`, `set_acyclic`, `refresh_acyclic`, `get_mut_acyclic`, with
// `new`, `make_mut` and `make_mut_acyclic` in an allocating half as now),
// implemented once each for `Arc<T>`, `Rc<T>` and `Gc<T>`, would leave
// `PtrMode` with its two pointer types, the node-only count and weak
// operations, and the pool locations. (cg-03)
// 2026-12-08 gemini: Factored sealed SharedPtr<T> and SharedPtrAlloc<T> traits
// implemented once each for Arc<T>, Rc<T>, and Gc<T> (with GAT AcyclicGuard
// adapted for tc-15), shrinking PtrMode/PtrAlloc to pointer types, pool
// locations, and kv_is_acyclic. Verified across all feature combinations, Miri,
// and ASAN+LSAN.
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
    type ChunkPtr: SharedPtr<ChunkInner<K, V, SIZE>>;
    type NodePtr: SharedPtr<NodeInner<K, V, Self, SIZE>>;

    #[cfg(feature = "pool")]
    const CHUNK_POOL_LOC: LocationId;
    #[cfg(feature = "pool")]
    const NODE_POOL_LOC: LocationId;

    #[inline(always)]
    fn kv_is_acyclic(_k: &K, _v: &V) -> bool {
        true
    }
}

/// Sealed allocation capability for [`PtrMode`].
///
/// For `ArcMode` and `RcMode` this adds no bounds beyond [`PtrMode`]; for
/// `GcMode` it enforces `K: Send + Sync, V: Send + Sync` as required by
/// `trashpit::Gc::new`.
pub trait PtrAlloc<K: Ord + Clone, V: Clone, const SIZE: usize>:
    PtrMode<
    K,
    V,
    SIZE,
    ChunkPtr: SharedPtrAlloc<ChunkInner<K, V, SIZE>>,
    NodePtr: SharedPtrAlloc<NodeInner<K, V, Self, SIZE>>,
>
{
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> PtrMode<K, V, SIZE> for ArcMode {
    type ChunkPtr = sync::Arc<ChunkInner<K, V, SIZE>>;
    type NodePtr = sync::Arc<NodeInner<K, V, Self, SIZE>>;

    #[cfg(feature = "pool")]
    const CHUNK_POOL_LOC: LocationId = location_id!();
    #[cfg(feature = "pool")]
    const NODE_POOL_LOC: LocationId = location_id!();
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> PtrAlloc<K, V, SIZE> for ArcMode {}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> PtrMode<K, V, SIZE> for RcMode {
    type ChunkPtr = rc::Rc<ChunkInner<K, V, SIZE>>;
    type NodePtr = rc::Rc<NodeInner<K, V, Self, SIZE>>;

    #[cfg(feature = "pool")]
    const CHUNK_POOL_LOC: LocationId = location_id!();
    #[cfg(feature = "pool")]
    const NODE_POOL_LOC: LocationId = location_id!();
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> PtrAlloc<K, V, SIZE> for RcMode {}

#[cfg(feature = "gc")]
impl<K, V, const SIZE: usize> PtrMode<K, V, SIZE> for GcMode
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    type ChunkPtr = trashpit::Gc<ChunkInner<K, V, SIZE>>;
    type NodePtr = trashpit::Gc<NodeInner<K, V, Self, SIZE>>;

    #[cfg(feature = "pool")]
    const CHUNK_POOL_LOC: LocationId = location_id!();
    #[cfg(feature = "pool")]
    const NODE_POOL_LOC: LocationId = location_id!();

    #[inline]
    fn kv_is_acyclic(k: &K, v: &V) -> bool {
        k.is_acyclic() && v.is_acyclic()
    }
}

#[cfg(feature = "gc")]
impl<K, V, const SIZE: usize> PtrAlloc<K, V, SIZE> for GcMode
where
    K: Ord + Clone + trashpit::Trace + Send + Sync + 'static,
    V: Clone + trashpit::Trace + Send + Sync + 'static,
{
}
