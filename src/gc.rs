//! Cycle-collected (`trashpit::Gc`) immutable maps and sets.
//!
//! These share the same tree implementation and API as [`crate::map`] and
//! [`crate::set`], backed by [`trashpit::Gc`] instead of `Arc`.
//!
//! # When to use `gc`
//!
//! Because persistent updates allocate new nodes and copy-on-write (`*_cow`)
//! methods copy whenever a node is shared, a map or set of immutable keys and
//! values can never form a reference cycle on its own. If your keys and values
//! do not contain interior mutability that can point back to the map or set,
//! use [`crate::map`] / [`crate::set`] (or [`crate::rc`] for single-threaded
//! use) instead.
//!
//! Use `gc` when keys or values hold cooperative interior mutability
//! ([`trashpit::GcMutex`], [`trashpit::GcRwLock`], or [`trashpit::GcOnceLock`])
//! that may point back to the map or set — for example, persistent
//! environments, closures/scopes, or cyclic graphs where an `Arc`-backed map
//! would hide the cycle from the collector and leak it.
//!
//! See the [`trashpit`] crate documentation for details on the [`trashpit::Trace`]
//! contract, cooperative locks, automatic vs. explicit [`trashpit::collect`],
//! and `Drop` lock-ordering rules.
//!
//! # Performance and `refresh_acyclic`
//!
//! Both [`map::Map`] and [`set::Set`] propagate `trashpit`'s static
//! (`MAY_CYCLE`) and dynamic (`ACYCLIC`) fast paths: maps whose keys and values
//! currently reach no cooperative locks stay on the lock-free clone/drop fast
//! path across persistent, COW, and pooled operations. Methods that hand out
//! `&mut V` (`get_mut_cow`, `get_or_insert_cow`, `iter_mut_cow`,
//! `range_mut_cow`) conservatively clear `ACYCLIC` on the nodes they visit; call
//! [`ChunkMap::refresh_acyclic`] after a batch of `&mut V` edits if the values
//! are acyclic to restore the fast path.
//!
//! # Example
//!
//! ```
//! use immutable_chunkmap::gc::map::MapM;
//! use trashpit::{Gc, GcMutex, Trace, TraceResult, Visitor, collect};
//!
//! #[derive(Clone)]
//! struct Cell(Gc<GcMutex<Option<MapM<&'static str, Cell>>>>);
//!
//! unsafe impl Trace for Cell {
//!     const MAY_CYCLE: bool = true;
//!     fn is_acyclic(&self) -> bool { self.0.is_acyclic() }
//!     fn trace(&self, v: &mut Visitor<'_>) -> TraceResult { self.0.trace(v) }
//! }
//!
//! let weak = {
//!     let cell = Cell(Gc::new(GcMutex::new(None)));
//!     let env = MapM::new().insert("self", cell.clone()).0;
//!     *cell.0.lock() = Some(env.clone());
//!     env.downgrade()
//! };
//!
//! collect();
//! assert!(weak.upgrade().is_none());
//! ```

use crate::{
    map::{ChunkMap, WeakChunkMapRef},
    ptr::GcMode,
    set::{ChunkSet, WeakChunkSetRef},
};

unsafe impl<K, V, const SIZE: usize> trashpit::Trace for ChunkMap<K, V, GcMode, SIZE>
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

unsafe impl<K, V, const SIZE: usize> trashpit::Trace
    for WeakChunkMapRef<K, V, GcMode, SIZE>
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

unsafe impl<K, const SIZE: usize> trashpit::Trace for ChunkSet<K, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
{
    const MAY_CYCLE: bool = K::MAY_CYCLE;

    #[inline]
    fn is_acyclic(&self) -> bool {
        self.0.is_acyclic()
    }

    #[inline]
    fn trace(&self, visitor: &mut trashpit::Visitor<'_>) -> trashpit::TraceResult {
        self.0.trace(visitor)
    }
}

unsafe impl<K, const SIZE: usize> trashpit::Trace for WeakChunkSetRef<K, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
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

impl<K, V, const SIZE: usize> ChunkMap<K, V, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
    V: Clone + trashpit::Trace + 'static,
{
    /// Recompute the dynamic `ACYCLIC` fast-path flag on uniquely owned,
    /// currently unflagged nodes and chunks.
    ///
    /// Methods that hand out `&mut V` (such as [`get_mut_cow`](Self::get_mut_cow),
    /// [`get_or_insert_cow`](Self::get_or_insert_cow),
    /// [`iter_mut_cow`](Self::iter_mut_cow), and
    /// [`range_mut_cow`](Self::range_mut_cow)) conservatively clear `ACYCLIC`
    /// along the paths they visit. Call this after a batch of such edits if the
    /// resulting values are acyclic to restore the lock-free clone/drop fast
    /// path. Already-acyclic subtrees are skipped in O(1), and shared nodes or
    /// chunks are left untouched without cloning.
    pub fn refresh_acyclic(&mut self) {
        self.0.refresh_acyclic();
    }
}

impl<K, const SIZE: usize> ChunkSet<K, GcMode, SIZE>
where
    K: Ord + Clone + trashpit::Trace + 'static,
{
    /// Recompute the dynamic `ACYCLIC` fast-path flag on uniquely owned,
    /// currently unflagged nodes and chunks.
    ///
    /// Already-acyclic subtrees are skipped in O(1), and shared nodes or chunks
    /// are left untouched without cloning.
    pub fn refresh_acyclic(&mut self) {
        self.0.refresh_acyclic();
    }
}

pub mod map {
    pub use crate::chunk::DEFAULT_SIZE;
    use crate::{
        avl,
        map::{ChunkMap, WeakChunkMapRef},
        ptr::GcMode,
    };

    /// An immutable map backed by `trashpit::Gc`. See [`ChunkMap`] for all methods.
    pub type Map<K, V, const SIZE: usize> = ChunkMap<K, V, GcMode, SIZE>;
    /// Map using a smaller chunk size, faster to update, slower to search.
    pub type MapS<K, V> = Map<K, V, { DEFAULT_SIZE / 2 }>;
    /// Map using the default chunk size, a good balance of update and search.
    pub type MapM<K, V> = Map<K, V, DEFAULT_SIZE>;
    /// Map using a larger chunk size, faster to search, slower to update.
    pub type MapL<K, V> = Map<K, V, { DEFAULT_SIZE * 2 }>;

    /// A weak reference to a `Gc`-backed map.
    pub type WeakMapRef<K, V, const SIZE: usize> = WeakChunkMapRef<K, V, GcMode, SIZE>;
    pub type WeakMapRefS<K, V> = WeakMapRef<K, V, { DEFAULT_SIZE / 2 }>;
    pub type WeakMapRefM<K, V> = WeakMapRef<K, V, DEFAULT_SIZE>;
    pub type WeakMapRefL<K, V> = WeakMapRef<K, V, { DEFAULT_SIZE * 2 }>;

    pub type NodeRef<'a, K, V, const SIZE: usize> = avl::NodeRef<'a, K, V, GcMode, SIZE>;
    pub type NodeHandle<K, V, const SIZE: usize> = avl::NodeHandle<K, V, GcMode, SIZE>;
    pub type Iter<'a, R, Q, K, V, const SIZE: usize> =
        avl::Iter<'a, R, Q, K, V, GcMode, SIZE>;
    pub type IterMut<'a, R, Q, K, V, const SIZE: usize> =
        avl::IterMut<'a, R, Q, K, V, GcMode, SIZE>;
}

pub mod set {
    pub use crate::chunk::DEFAULT_SIZE;
    use crate::{
        ptr::GcMode,
        set::{ChunkSet, ChunkSetIter, WeakChunkSetRef},
    };

    /// An immutable set backed by `trashpit::Gc`. See [`ChunkSet`] for all methods.
    pub type Set<K, const SIZE: usize> = ChunkSet<K, GcMode, SIZE>;
    /// Set with a smaller chunk size, faster to update, slower to search.
    pub type SetS<K> = Set<K, { DEFAULT_SIZE / 2 }>;
    /// Set with the default chunk size, a good balance of search and update performance.
    pub type SetM<K> = Set<K, DEFAULT_SIZE>;
    /// Set with a larger chunk size, faster to search, slower to update.
    pub type SetL<K> = Set<K, { DEFAULT_SIZE * 2 }>;

    /// A weak reference to a `Gc`-backed set.
    pub type WeakSetRef<K, const SIZE: usize> = WeakChunkSetRef<K, GcMode, SIZE>;
    pub type WeakSetRefS<K> = WeakSetRef<K, { DEFAULT_SIZE / 2 }>;
    pub type WeakSetRefM<K> = WeakSetRef<K, DEFAULT_SIZE>;
    pub type WeakSetRefL<K> = WeakSetRef<K, { DEFAULT_SIZE * 2 }>;

    pub type SetIter<'a, R, Q, K, const SIZE: usize> =
        ChunkSetIter<'a, R, Q, K, GcMode, SIZE>;
}
