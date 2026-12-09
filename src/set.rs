pub use crate::chunk::DEFAULT_SIZE;
use crate::{
    avl::{Iter, NodeHandle, NodeRef, Tree, WeakTree},
    ptr::{ArcMode, PtrAlloc, PtrMode},
};
use core::{
    borrow::Borrow,
    cmp::{Eq, Ord, Ordering, PartialEq, PartialOrd},
    default::Default,
    fmt::{self, Debug, Formatter},
    hash::{Hash, Hasher},
    iter::FromIterator,
    ops::{RangeBounds, RangeFull},
};

#[cfg(feature = "serde")]
use serde::{
    de::{SeqAccess, Visitor},
    ser::SerializeSeq,
    Deserialize, Deserializer, Serialize, Serializer,
};

#[cfg(feature = "serde")]
use core::marker::PhantomData;

#[cfg(feature = "rayon")]
use rayon::{
    iter::{FromParallelIterator, IntoParallelIterator},
    prelude::*,
};

/// This set uses a similar strategy to BTreeSet to ensure cache
/// efficient performance on modern hardware while still providing
/// log(N) get, insert, and remove operations.
/// # Examples
/// ```
/// # extern crate alloc;
/// use alloc::string::String;
/// use self::immutable_chunkmap::set::SetM;
///
/// let m =
///    SetM::new()
///    .insert(String::from("1")).0
///    .insert(String::from("2")).0
///    .insert(String::from("3")).0;
///
/// assert_eq!(m.contains("1"), true);
/// assert_eq!(m.contains("2"), true);
/// assert_eq!(m.contains("3"), true);
/// assert_eq!(m.contains("4"), false);
///
/// for k in &m { println!("{}", k) }
/// ```
/// Generic immutable chunk-set parameterized over its pointer mode [`PtrMode`].
///
/// Most callers should use the concrete type aliases in [`crate::set`] (`Arc`),
/// [`crate::rc::set`] (`Rc`), or (with the `gc` feature) `gc::set` (`trashpit::Gc`).
#[derive(Clone)]
#[repr(transparent)]
pub struct ChunkSet<K: Ord + Clone, P: PtrMode<K, (), SIZE>, const SIZE: usize>(
    pub(crate) Tree<K, (), P, SIZE>,
);

/// An immutable set backed by `Arc`. See [`ChunkSet`] for all methods.
pub type Set<K, const SIZE: usize> = ChunkSet<K, ArcMode, SIZE>;

/// set with a smaller chunk size, faster to update, slower to search
pub type SetS<K> = Set<K, { DEFAULT_SIZE / 2 }>;

/// set with the default chunk size, a good balance of search and update performance
pub type SetM<K> = Set<K, DEFAULT_SIZE>;

/// set with a larger chunk size, faster to search, slower to update
pub type SetL<K> = Set<K, { DEFAULT_SIZE * 2 }>;

/// A weak reference to a [`ChunkSet`].
#[derive(Clone)]
pub struct WeakChunkSetRef<K: Ord + Clone, P: PtrMode<K, (), SIZE>, const SIZE: usize>(
    pub(crate) WeakTree<K, (), P, SIZE>,
);

/// A weak reference to a [`Set`].
pub type WeakSetRef<K, const SIZE: usize> = WeakChunkSetRef<K, ArcMode, SIZE>;

pub type WeakSetRefS<K> = WeakSetRef<K, { DEFAULT_SIZE / 2 }>;
pub type WeakSetRefM<K> = WeakSetRef<K, DEFAULT_SIZE>;
pub type WeakSetRefL<K> = WeakSetRef<K, { DEFAULT_SIZE * 2 }>;

impl<K, P, const SIZE: usize> WeakChunkSetRef<K, P, SIZE>
where
    K: Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    pub fn upgrade(&self) -> Option<ChunkSet<K, P, SIZE>> {
        self.0.upgrade().map(ChunkSet)
    }
}

impl<K, P, const SIZE: usize> Hash for ChunkSet<K, P, SIZE>
where
    K: Hash + Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.hash(state)
    }
}

impl<K, P, const SIZE: usize> Default for ChunkSet<K, P, SIZE>
where
    K: Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    fn default() -> ChunkSet<K, P, SIZE> {
        ChunkSet::new()
    }
}

impl<K, P, const SIZE: usize> PartialEq for ChunkSet<K, P, SIZE>
where
    K: Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    fn eq(&self, other: &ChunkSet<K, P, SIZE>) -> bool {
        self.0 == other.0
    }
}

impl<K, P, const SIZE: usize> Eq for ChunkSet<K, P, SIZE>
where
    K: Eq + Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
}

impl<K, P, const SIZE: usize> PartialOrd for ChunkSet<K, P, SIZE>
where
    K: Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    fn partial_cmp(&self, other: &ChunkSet<K, P, SIZE>) -> Option<Ordering> {
        self.0.partial_cmp(&other.0)
    }
}

impl<K, P, const SIZE: usize> Ord for ChunkSet<K, P, SIZE>
where
    K: Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    fn cmp(&self, other: &ChunkSet<K, P, SIZE>) -> Ordering {
        self.0.cmp(&other.0)
    }
}

impl<K, P, const SIZE: usize> Debug for ChunkSet<K, P, SIZE>
where
    K: Debug + Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.debug_set().entries(self.into_iter()).finish()
    }
}

impl<K, P, const SIZE: usize> FromIterator<K> for ChunkSet<K, P, SIZE>
where
    K: Ord + Clone,
    P: PtrAlloc<K, (), SIZE>,
{
    fn from_iter<T: IntoIterator<Item = K>>(iter: T) -> Self {
        ChunkSet::new().insert_many(iter)
    }
}

pub struct ChunkSetIter<
    'a,
    R: RangeBounds<Q> + 'a,
    Q: Ord + ?Sized,
    K: 'a + Clone + Ord + Borrow<Q>,
    P: PtrMode<K, (), SIZE>,
    const SIZE: usize,
>(Iter<'a, R, Q, K, (), P, SIZE>);

pub type SetIter<'a, R, Q, K, const SIZE: usize> =
    ChunkSetIter<'a, R, Q, K, ArcMode, SIZE>;

impl<'a, R, Q, K, P, const SIZE: usize> Iterator for ChunkSetIter<'a, R, Q, K, P, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Clone + Ord + Borrow<Q>,
    P: PtrMode<K, (), SIZE>,
{
    type Item = &'a K;
    fn next(&mut self) -> Option<Self::Item> {
        self.0.next().map(|(k, ())| k)
    }
}

impl<'a, R, Q, K, P, const SIZE: usize> DoubleEndedIterator
    for ChunkSetIter<'a, R, Q, K, P, SIZE>
where
    Q: Ord + ?Sized,
    R: RangeBounds<Q> + 'a,
    K: 'a + Clone + Ord + Borrow<Q>,
    P: PtrMode<K, (), SIZE>,
{
    fn next_back(&mut self) -> Option<Self::Item> {
        self.0.next_back().map(|(k, ())| k)
    }
}

impl<'a, K, P, const SIZE: usize> IntoIterator for &'a ChunkSet<K, P, SIZE>
where
    K: 'a + Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    type Item = &'a K;
    type IntoIter = ChunkSetIter<'a, RangeFull, K, K, P, SIZE>;
    fn into_iter(self) -> Self::IntoIter {
        ChunkSetIter(self.0.into_iter())
    }
}

#[cfg(feature = "serde")]
impl<V, P, const SIZE: usize> Serialize for ChunkSet<V, P, SIZE>
where
    V: Serialize + Clone + Ord,
    P: PtrMode<V, (), SIZE>,
{
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        let mut seq = serializer.serialize_seq(Some(self.len()))?;
        for v in self {
            seq.serialize_element(v)?
        }
        seq.end()
    }
}

#[cfg(feature = "serde")]
struct SetVisitor<V: Clone + Ord, P: PtrMode<V, (), SIZE>, const SIZE: usize> {
    marker: PhantomData<fn() -> ChunkSet<V, P, SIZE>>,
}

#[cfg(feature = "serde")]
impl<'a, V, P, const SIZE: usize> Visitor<'a> for SetVisitor<V, P, SIZE>
where
    V: Deserialize<'a> + Clone + Ord,
    P: PtrAlloc<V, (), SIZE>,
{
    type Value = ChunkSet<V, P, SIZE>;

    fn expecting(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
        formatter.write_str("expecting an immutable_chunkmap::Set")
    }

    fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'a>,
    {
        let mut t = ChunkSet::<V, P, SIZE>::new();
        while let Some(v) = seq.next_element()? {
            t.insert_cow(v);
        }
        Ok(t)
    }
}

#[cfg(feature = "serde")]
impl<'a, V, P, const SIZE: usize> Deserialize<'a> for ChunkSet<V, P, SIZE>
where
    V: Deserialize<'a> + Clone + Ord,
    P: PtrAlloc<V, (), SIZE>,
{
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'a>,
    {
        deserializer.deserialize_seq(SetVisitor {
            marker: PhantomData,
        })
    }
}

#[cfg(feature = "rayon")]
impl<'a, V, P, const SIZE: usize> IntoParallelIterator for &'a ChunkSet<V, P, SIZE>
where
    V: 'a + Ord + Clone + Send + Sync,
    P: PtrMode<V, (), SIZE>,
{
    type Item = &'a V;
    type Iter = rayon::vec::IntoIter<&'a V>;

    fn into_par_iter(self) -> Self::Iter {
        self.into_iter().collect::<Vec<_>>().into_par_iter()
    }
}

#[cfg(feature = "rayon")]
impl<V, P, const SIZE: usize> FromParallelIterator<V> for ChunkSet<V, P, SIZE>
where
    V: Ord + Clone + Send + Sync,
    P: PtrAlloc<V, (), SIZE>,
    Self: Send + Sync,
{
    fn from_par_iter<I>(i: I) -> Self
    where
        I: IntoParallelIterator<Item = V>,
    {
        i.into_par_iter()
            .fold_with(Self::new(), |mut m, v| {
                m.insert_cow(v);
                m
            })
            .reduce_with(|m0, m1| m0.union(&m1))
            .unwrap_or_else(Self::new)
    }
}

impl<K, P, const SIZE: usize> ChunkSet<K, P, SIZE>
where
    K: Ord + Clone,
    P: PtrMode<K, (), SIZE>,
{
    /// Create a new empty set
    pub fn new() -> Self {
        ChunkSet(Tree::new())
    }

    /// The root of the set's tree, `None` when empty; see
    /// [`ChunkMap::root`](crate::map::ChunkMap::root).
    pub fn root(&self) -> Option<NodeRef<'_, K, (), P, SIZE>> {
        self.0.root()
    }

    /// A set over the tree rooted at `root`.
    pub fn from_root(root: Option<NodeHandle<K, (), P, SIZE>>) -> Self {
        ChunkSet(Tree::from_root(root))
    }

    /// Create a weak reference to this set
    pub fn downgrade(&self) -> WeakChunkSetRef<K, P, SIZE> {
        WeakChunkSetRef(self.0.downgrade())
    }

    /// Return the number of strong references to this set (0 if empty;
    /// equivalent to `Arc::strong_count` / `Rc::strong_count` /
    /// `trashpit::Gc::strong_count` on the root node).
    pub fn strong_count(&self) -> usize {
        self.0.strong_count()
    }

    /// Return the number of weak references to this set (0 if empty).
    ///
    /// In `Arc` and `Rc` modes this is the exact number of live
    /// [`WeakChunkSetRef`] handles (equivalent to `Arc::weak_count` /
    /// `Rc::weak_count`). In `gc` mode (`trashpit::Gc::weak_count`), this is an
    /// upper bound that also includes internal cycle-collector pins: a set
    /// recently dropped while shared may report a non-zero weak count with no
    /// `WeakChunkSetRef` alive until `trashpit::collect()` runs.
    pub fn weak_count(&self) -> usize {
        self.0.weak_count()
    }

    /// return true if the set contains k, else false. Runs in
    /// log(N) time and constant space. where N is the size of
    /// the set.
    pub fn contains<'a, Q>(&'a self, k: &Q) -> bool
    where
        Q: ?Sized + Ord,
        K: Borrow<Q>,
    {
        self.0.get(k).is_some()
    }

    /// return a reference to the item in the set that is equal to the
    /// given value, or None if no such value exists.
    pub fn get<'a, Q>(&'a self, k: &Q) -> Option<&'a K>
    where
        Q: ?Sized + Ord,
        K: Borrow<Q>,
    {
        self.0.get_key(k)
    }

    /// get the number of elements in the map O(1) time and space
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// return an iterator over the subset of elements in the
    /// set that are within the specified range.
    ///
    /// The returned iterator runs in O(log(N) + M) time, and
    /// constant space. N is the number of elements in the
    /// tree, and M is the number of elements you examine.
    ///
    /// if lbound >= ubound the returned iterator will be empty
    pub fn range<'a, Q, R>(&'a self, r: R) -> ChunkSetIter<'a, R, Q, K, P, SIZE>
    where
        Q: Ord + ?Sized + 'a,
        K: 'a + Clone + Ord + Borrow<Q>,
        R: RangeBounds<Q> + 'a,
    {
        ChunkSetIter(self.0.range(r))
    }
}

impl<K, P, const SIZE: usize> ChunkSet<K, P, SIZE>
where
    K: Ord + Clone,
    P: PtrAlloc<K, (), SIZE>,
{
    /// This will insert many elements at once, and is
    /// potentially a lot faster than inserting one by one,
    /// especially if the data is sorted.
    ///
    /// #Examples
    ///```
    /// use self::immutable_chunkmap::set::SetM;
    ///
    /// let mut v = vec![1, 10, -12, 44, 50];
    /// v.sort_unstable();
    ///
    /// let m = SetM::new().insert_many(v.iter().map(|k| *k));
    ///
    /// for k in &v {
    ///   assert_eq!(m.contains(k), true)
    /// }
    /// ```
    pub fn insert_many<E: IntoIterator<Item = K>>(&self, elts: E) -> Self {
        let root = self.0.insert_many(elts.into_iter().map(|k| (k, ())));
        ChunkSet(root)
    }

    /// Remove multiple elements in a single pass. Similar performance
    /// to insert_many.
    pub fn remove_many<Q, E>(&self, elts: E) -> Self
    where
        Q: Ord,
        K: Borrow<Q>,
        E: IntoIterator<Item = Q>,
    {
        let root = self
            .0
            .update_many(elts.into_iter().map(|k| (k, ())), &mut |_, _, _| None);
        ChunkSet(root)
    }

    /// This is just slightly wierd, however if you have a bunch of
    /// borrowed forms of members of the set, and you want to look at
    /// the real entries and possibly add/update/remove them, then
    /// this method is for you.
    pub fn update_many<Q, E, F>(&self, elts: E, mut f: F) -> Self
    where
        Q: Ord,
        K: Borrow<Q>,
        E: IntoIterator<Item = Q>,
        F: FnMut(Q, Option<&K>) -> Option<K>,
    {
        let root =
            self.0
                .update_many(elts.into_iter().map(|k| (k, ())), &mut |q, (), cur| {
                    let cur = cur.map(|(k, ())| k);
                    f(q, cur).map(|k| (k, ()))
                });
        ChunkSet(root)
    }

    /// return a new set with k inserted into it. If k already
    /// exists in the old set return true, else false. If the
    /// element already exists in the set memory will not be
    /// allocated.
    pub fn insert(&self, k: K) -> (Self, bool) {
        if self.contains(&k) {
            (self.clone(), true)
        } else {
            (ChunkSet(self.0.insert(k, ()).0), false)
        }
    }

    /// insert `k` with copy on write semantics. if `self` is a unique
    /// reference to the set, then k will be inserted in
    /// place. Otherwise, only the parts of the set necessary to
    /// insert `k` will be copied, and then the copies will be
    /// mutated. self will share all the parts that weren't modfied
    /// with any previous clones.
    pub fn insert_cow(&mut self, k: K) -> bool {
        self.0.insert_cow(k, ()).is_some()
    }

    /// return a new set with k removed. Runs in log(N) time
    /// and log(N) space, where N is the size of the set
    pub fn remove<Q: ?Sized + Ord>(&self, k: &Q) -> (Self, bool)
    where
        K: Borrow<Q>,
    {
        let (t, prev) = self.0.remove(k);
        (ChunkSet(t), prev.is_some())
    }

    /// remove `k` from the set in place with copy on write semantics
    /// (see `insert_cow`). return true if `k` was in the set.
    pub fn remove_cow<Q: ?Sized + Ord>(&mut self, k: &Q) -> bool
    where
        K: Borrow<Q>,
    {
        self.0.remove_cow(k).is_some()
    }

    /// return the union of 2 sets. Runs in O(log(N) + M) time and
    /// space, where N is the largest of the two sets, and M is the
    /// number of chunks that intersect, which is roughly proportional
    /// to the size of the intersection.
    ///
    /// # Examples
    /// ```
    /// use core::iter::FromIterator;
    /// use self::immutable_chunkmap::set::SetM;
    ///
    /// let s0 = SetM::from_iter(0..10);
    /// let s1 = SetM::from_iter(5..15);
    /// let s2 = s0.union(&s1);
    /// for i in 0..15 {
    ///     assert!(s2.contains(&i));
    /// }
    /// ```
    pub fn union(&self, other: &Self) -> Self {
        ChunkSet(Tree::union(&self.0, &other.0, &mut |_, (), ()| Some(())))
    }

    /// return the intersection of 2 sets. Runs in O(log(N) + M) time
    /// and space, where N is the smallest of the two sets, and M is
    /// the number of intersecting chunks.
    ///
    /// # Examples
    /// use core::iter::FromIterator;
    /// use self::immutable_chunkmap::set::SetM;
    ///
    /// let s0 = SetM::from_iter(0..100);
    /// let s1 = SetM::from_iter(20..50);
    /// let s2 = s0.intersect(&s1);
    ///
    /// assert!(s2.len() == 30);
    /// for i in 0..100 {
    ///     if i < 20 || i >= 50 {
    ///         assert!(!s2.contains(&i));
    ///     } else {
    ///         assert!(s2.contains(&i));
    ///     }
    /// }
    pub fn intersect(&self, other: &Self) -> Self {
        ChunkSet(Tree::intersect(
            &self.0,
            &other.0,
            &mut |_, (), ()| Some(()),
        ))
    }

    /// Return the difference of two sets. Runs in O(log(N) + M) time
    /// and space, where N is the smallest of the two sets, and M is
    /// the number of intersecting chunks.
    ///
    /// # Examples
    /// ```
    /// use core::iter::FromIterator;
    /// use self::immutable_chunkmap::set::SetM;
    ///
    /// let s0 = SetM::from_iter(0..100);
    /// let s1 = SetM::from_iter(0..50);
    /// let s2 = s0.diff(&s1);
    ///
    /// assert!(s2.len() == 50);
    /// for i in 0..50 {
    ///     assert!(!s2.contains(&i));
    /// }
    /// for i in 50..100 {
    ///     assert!(s2.contains(&i));
    /// }
    /// ```
    pub fn diff(&self, other: &Self) -> Self {
        ChunkSet(Tree::diff(&self.0, &other.0, &mut |_, (), ()| None))
    }
}

impl<K, P, const SIZE: usize> ChunkSet<K, P, SIZE>
where
    K: Ord + Clone + Debug,
    P: PtrMode<K, (), SIZE>,
{
    #[allow(dead_code)]
    pub(crate) fn invariant(&self) -> () {
        self.0.invariant()
    }
}
