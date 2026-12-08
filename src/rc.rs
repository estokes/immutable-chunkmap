//! Single-threaded reference-counted (`Rc`) immutable maps and sets.
//!
//! These share the same tree implementation and API as [`crate::map`] and
//! [`crate::set`], backed by [`alloc::rc::Rc`] instead of `Arc` so they avoid
//! atomic reference-count operations and do not require `Send`/`Sync` values.

pub mod map {
    pub use crate::chunk::DEFAULT_SIZE;
    use crate::{
        avl,
        map::{ChunkMap, WeakChunkMapRef},
        ptr::RcMode,
    };

    /// An immutable map backed by `Rc`. See [`ChunkMap`] for all methods.
    pub type Map<K, V, const SIZE: usize> = ChunkMap<K, V, RcMode, SIZE>;
    /// Map using a smaller chunk size, faster to update, slower to search.
    pub type MapS<K, V> = Map<K, V, { DEFAULT_SIZE / 2 }>;
    /// Map using the default chunk size, a good balance of update and search.
    pub type MapM<K, V> = Map<K, V, DEFAULT_SIZE>;
    /// Map using a larger chunk size, faster to search, slower to update.
    pub type MapL<K, V> = Map<K, V, { DEFAULT_SIZE * 2 }>;

    /// A weak reference to an `Rc`-backed map.
    pub type WeakMapRef<K, V, const SIZE: usize> = WeakChunkMapRef<K, V, RcMode, SIZE>;
    pub type WeakMapRefS<K, V> = WeakMapRef<K, V, { DEFAULT_SIZE / 2 }>;
    pub type WeakMapRefM<K, V> = WeakMapRef<K, V, DEFAULT_SIZE>;
    pub type WeakMapRefL<K, V> = WeakMapRef<K, V, { DEFAULT_SIZE * 2 }>;

    pub type NodeRef<'a, K, V, const SIZE: usize> = avl::NodeRef<'a, K, V, RcMode, SIZE>;
    pub type NodeHandle<K, V, const SIZE: usize> = avl::NodeHandle<K, V, RcMode, SIZE>;
    pub type Iter<'a, R, Q, K, V, const SIZE: usize> =
        avl::Iter<'a, R, Q, K, V, RcMode, SIZE>;
    pub type IterMut<'a, R, Q, K, V, const SIZE: usize> =
        avl::IterMut<'a, R, Q, K, V, RcMode, SIZE>;
}

pub mod set {
    pub use crate::chunk::DEFAULT_SIZE;
    use crate::{
        ptr::RcMode,
        set::{ChunkSet, ChunkSetIter, WeakChunkSetRef},
    };

    /// An immutable set backed by `Rc`. See [`ChunkSet`] for all methods.
    pub type Set<K, const SIZE: usize> = ChunkSet<K, RcMode, SIZE>;
    /// Set with a smaller chunk size, faster to update, slower to search.
    pub type SetS<K> = Set<K, { DEFAULT_SIZE / 2 }>;
    /// Set with the default chunk size, a good balance of search and update performance.
    pub type SetM<K> = Set<K, DEFAULT_SIZE>;
    /// Set with a larger chunk size, faster to search, slower to update.
    pub type SetL<K> = Set<K, { DEFAULT_SIZE * 2 }>;

    /// A weak reference to an `Rc`-backed set.
    pub type WeakSetRef<K, const SIZE: usize> = WeakChunkSetRef<K, RcMode, SIZE>;
    pub type WeakSetRefS<K> = WeakSetRef<K, { DEFAULT_SIZE / 2 }>;
    pub type WeakSetRefM<K> = WeakSetRef<K, DEFAULT_SIZE>;
    pub type WeakSetRefL<K> = WeakSetRef<K, { DEFAULT_SIZE * 2 }>;

    pub type SetIter<'a, R, Q, K, const SIZE: usize> =
        ChunkSetIter<'a, R, Q, K, RcMode, SIZE>;
}
