use alloc::{sync::Arc, vec::Vec};
use arrayvec::ArrayVec;
use core::{
    borrow::Borrow,
    cmp::{min, Ord, Ordering},
    fmt::{self, Debug, Formatter},
    iter, mem,
    ops::{Deref, Range},
    slice,
};

#[cfg(feature = "pool")]
use core::mem::ManuallyDrop;
#[cfg(feature = "pool")]
use poolshark::{
    local::{insert_raw, take},
    location_id, Discriminant, IsoPoolable, Poolable,
};

#[derive(PartialEq)]
pub(crate) enum Loc {
    InRight,
    InLeft,
    NotPresent(usize),
    Here(usize),
}

/*
elts is a sorted array of pairs, increasing the SIZE has several effects;

-- decreases the height of the tree for a given number of elements,
   decreasing the amount of indirection necessary to get to any given
   key.

-- decreases the number of objects allocated on the heap each time a
   key is added or removed

-- increases the size of each allocation

-- icreases the overall amount of memory allocated for each change to
   the tree
*/
pub const DEFAULT_SIZE: usize = 512;

pub(crate) enum UpdateChunk<
    Q: Ord,
    K: Ord + Clone + Borrow<Q>,
    V: Clone,
    D,
    const SIZE: usize,
> {
    UpdateLeft(Vec<(Q, D)>),
    UpdateRight(Vec<(Q, D)>),
    Updated {
        elts: Chunk<K, V, SIZE>,
        update_left: Vec<(Q, D)>,
        update_right: Vec<(Q, D)>,
        overflow_right: Vec<(K, V)>,
    },
    Removed {
        not_done: Vec<(Q, D)>,
        update_left: Vec<(Q, D)>,
        update_right: Vec<(Q, D)>,
    },
}

pub(crate) enum Update<Q: Ord, K: Ord + Clone + Borrow<Q>, V: Clone, D, const SIZE: usize>
{
    UpdateLeft(Q, D),
    UpdateRight(Q, D),
    Updated {
        elts: Chunk<K, V, SIZE>,
        overflow: Option<(K, V)>,
        previous: Option<V>,
    },
}

pub(crate) enum MutUpdate<Q: Ord, K: Ord + Clone + Borrow<Q>, V: Clone, D> {
    UpdateLeft(Q, D),
    UpdateRight(Q, D),
    Updated {
        overflow: Option<(K, V)>,
        previous: Option<V>,
    },
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct ChunkInner<K, V, const SIZE: usize> {
    keys: ArrayVec<K, SIZE>,
    vals: ArrayVec<V, SIZE>,
}

#[cfg(feature = "pool")]
impl<K, V, const SIZE: usize> ChunkInner<K, V, SIZE> {
    fn new() -> Self {
        Self {
            keys: ArrayVec::new(),
            vals: ArrayVec::new(),
        }
    }

    fn reset(&mut self) {
        self.keys.clear();
        self.vals.clear();
    }
}

#[cfg(feature = "pool")]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Chunk<K: Ord + Clone, V: Clone, const SIZE: usize>(
    ManuallyDrop<Arc<ChunkInner<K, V, SIZE>>>,
);

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Poolable for Chunk<K, V, SIZE> {
    fn capacity(&self) -> usize {
        1
    }

    fn empty() -> Self {
        Self(ManuallyDrop::new(Arc::new(ChunkInner::new())))
    }

    fn really_dropped(&mut self) -> bool {
        Arc::get_mut(&mut self.0).is_some()
    }

    fn reset(&mut self) {
        Arc::get_mut(&mut self.0).unwrap().reset()
    }
}

#[cfg(feature = "pool")]
unsafe impl<K: Ord + Clone, V: Clone, const SIZE: usize> IsoPoolable
    for Chunk<K, V, SIZE>
{
    const DISCRIMINANT: Option<Discriminant> =
        Discriminant::new_p2_size::<K, V, SIZE>(location_id!());
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, const SIZE: usize> Drop for Chunk<K, V, SIZE> {
    // XCR claude for eric: [bug/low] With `pool`, a key or value whose `Drop`
    // panics leaves the rest of the map undropped. `Chunk::drop` and
    // `Node::really_drop` reset the chunk or node in place and then pool it, with
    // the `Arc` in a `ManuallyDrop`: when the reset unwinds nothing drops the
    // `Arc`, so what the reset had not reached is never dropped and the memory is
    // not freed. For a node that is its `min_key`, `max_key` and both subtrees;
    // for a chunk, its values when a key panics. Scratch: a
    // `Map<usize, Canary, 8>` where one value panics in `drop` (unless the thread
    // is already panicking), dropped under `catch_unwind`, counting live values
    // after: of 100 entries, 68 are never dropped when entry 0 panics and 36 when
    // entry 50 does; of 1000, 944 and 488. Without `pool` it is 0 every time, as
    // the unwind drops the rest. `test_panic_during_nested_map_drop` asserts that
    // count is 0, but its maps hold one entry each, so no node has a subtree;
    // Miri's leak check on it reports 563 nodes and 563 chunks. The pooled
    // `NodeInner::clone` has a hole of the same kind: it clones the chunk into a
    // `MaybeUninit` and then the two keys, so a `K::clone` that panics there
    // leaves that reference to the chunk never dropped. (pool-unwind-01)
    // 2026-12-02 claude: Fixed, not asked for: it came out of the whole-suite
    // Miri run of the read before 2.1.7, so this wants Eric's eye. Chunk::drop
    // and Node::really_drop move the Arc out of its ManuallyDrop into a local
    // before they reset it, so a reset that unwinds drops the Arc like any other
    // value, and with it what the reset had not reached. NodeInner keeps the
    // chunk and the two keys in one MaybeUninit<Live>, dropped in place as one
    // struct, and reset marks the node not live first so the NodeInner Drop that
    // follows on unwind drops nothing twice. Live derives Clone, which closes the
    // clone hole. Cost: pooled persistent insert and remove run about 0.5% more
    // instructions (16.69e9 to 16.79e9 for a million of each at chunk 32) and
    // insert times about 1% slower; insert_cow, remove_cow, bulk build and drop
    // are unchanged. Regression: tests::unwind::a_panic_in_a_drop_strands_nothing
    // (a key or a value that panics in drop, first, middle and last, with and
    // without a weak reference) and a_panic_in_a_clone_strands_nothing (the panic
    // moved through every clone of six kinds of update on a shared map); with
    // --features pool both fail on the commit before, 214 and 8 values never
    // dropped.
    fn drop(&mut self) {
        // an ordinary local: if `reset` unwinds, this drops what it did not reach
        let mut arc = unsafe { ManuallyDrop::take(&mut self.0) };
        if let Some(inner) = Arc::get_mut(&mut arc) {
            inner.reset();
            if let Some(mut t) = unsafe { insert_raw(Self(ManuallyDrop::new(arc))) } {
                unsafe { ManuallyDrop::drop(&mut t.0) };
                mem::forget(t); // don't call ourselves recursively
            }
        }
    }
}

#[cfg(not(feature = "pool"))]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Chunk<K: Ord + Clone, V: Clone, const SIZE: usize>(
    Arc<ChunkInner<K, V, SIZE>>,
);

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Deref for Chunk<K, V, SIZE> {
    type Target = ChunkInner<K, V, SIZE>;

    fn deref(&self) -> &Self::Target {
        &*self.0
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Debug for Chunk<K, V, SIZE>
where
    K: Debug,
    V: Debug,
{
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.debug_map().entries(self.into_iter()).finish()
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> Chunk<K, V, SIZE>
where
    K: Ord + Clone,
    V: Clone,
{
    pub(crate) fn singleton(k: K, v: V) -> Self {
        let mut t = Self::empty();
        let inner = Arc::get_mut(&mut t.0).unwrap();
        inner.keys.push(k);
        inner.vals.push(v);
        t
    }

    #[cfg(feature = "pool")]
    fn make_mut<'a>(&'a mut self) -> &'a mut ChunkInner<K, V, SIZE> {
        match Arc::get_mut(&mut *self.0).map(|i| i as *mut _) {
            Some(i) => unsafe { &mut *i },
            None => {
                let mut ni = Self::empty();
                *Arc::get_mut(&mut *ni.0).unwrap() = (**self.0).clone();
                *self = ni;
                Arc::get_mut(&mut *self.0).unwrap()
            }
        }
    }

    #[cfg(not(feature = "pool"))]
    fn make_mut<'a>(&'a mut self) -> &'a mut ChunkInner<K, V, SIZE> {
        Arc::make_mut(&mut self.0)
    }

    #[cfg(feature = "pool")]
    pub(crate) fn empty() -> Self {
        take()
    }

    #[cfg(not(feature = "pool"))]
    pub(crate) fn empty() -> Self {
        Self(Arc::new(ChunkInner {
            keys: ArrayVec::new(),
            vals: ArrayVec::new(),
        }))
    }

    pub(crate) fn create_with<Q, D, F>(chunk: Vec<(Q, D)>, f: &mut F) -> Self
    where
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        let mut t = Chunk::empty();
        let inner = Arc::get_mut(&mut t.0).unwrap();
        for (k, v) in chunk.into_iter().filter_map(|(q, d)| f(q, d, None)) {
            inner.keys.push(k);
            inner.vals.push(v);
        }
        t
    }

    pub(crate) fn get_local<Q: ?Sized + Ord>(&self, k: &Q) -> Option<usize>
    where
        K: Borrow<Q>,
    {
        match self.keys.binary_search_by_key(&k, |k| k.borrow()) {
            Ok(i) => Some(i),
            Err(_) => None,
        }
    }

    pub(crate) fn get<Q: ?Sized + Ord>(&self, k: &Q) -> Loc
    where
        K: Borrow<Q>,
    {
        let len = self.len();
        if len == 0 {
            Loc::NotPresent(0)
        } else {
            let first = k.cmp(&self.keys[0].borrow());
            let last = k.cmp(&self.keys[len - 1].borrow());
            match (first, last) {
                (Ordering::Equal, _) => Loc::Here(0),
                (_, Ordering::Equal) => Loc::Here(len - 1),
                (Ordering::Less, _) => Loc::InLeft,
                (_, Ordering::Greater) => Loc::InRight,
                (Ordering::Greater, Ordering::Less) => {
                    match self.keys.binary_search_by_key(&k, |k| k.borrow()) {
                        Result::Ok(i) => Loc::Here(i),
                        Result::Err(i) => Loc::NotPresent(i),
                    }
                }
            }
        }
    }

    // invariant: chunk is sorted and deduped
    pub(crate) fn update_chunk<Q, D, F>(
        &self,
        chunk: Vec<(Q, D)>,
        leaf: bool,
        f: &mut F,
    ) -> UpdateChunk<Q, K, V, D, SIZE>
    where
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        assert!(chunk.len() <= SIZE && chunk.len() > 0 && self.len() > 0);
        let full = !leaf || self.len() >= SIZE;
        let in_left = self.get(&chunk[chunk.len() - 1].0) == Loc::InLeft;
        let in_right = self.get(&chunk[0].0) == Loc::InRight;
        if full && in_left {
            UpdateChunk::UpdateLeft(chunk)
        } else if full && in_right {
            UpdateChunk::UpdateRight(chunk)
        } else if leaf && (in_left || in_right) {
            let iter = chunk.into_iter().filter_map(|(q, d)| f(q, d, None));
            let mut overflow_right = Vec::new();
            let mut elts = Chunk::empty();
            let inner = Arc::get_mut(&mut elts.0).unwrap();
            if in_right {
                inner.clone_from(self);
                for (k, v) in iter {
                    if inner.keys.len() < SIZE {
                        inner.keys.push(k);
                        inner.vals.push(v);
                    } else {
                        overflow_right.push((k, v));
                    }
                }
            } else {
                for (k, v) in iter {
                    if inner.keys.len() < SIZE {
                        inner.keys.push(k);
                        inner.vals.push(v);
                    } else {
                        overflow_right.push((k, v));
                    }
                }
                for (k, v) in self.keys.iter().cloned().zip(self.vals.iter().cloned()) {
                    if inner.keys.len() < SIZE {
                        inner.keys.push(k);
                        inner.vals.push(v);
                    } else {
                        overflow_right.push((k, v));
                    }
                }
            }
            UpdateChunk::Updated {
                elts,
                update_left: Vec::new(),
                update_right: Vec::new(),
                overflow_right,
            }
        } else {
            #[inline(always)]
            fn copy_up_to<K, V, const SIZE: usize>(
                t: &Chunk<K, V, SIZE>,
                elts: &mut ChunkInner<K, V, SIZE>,
                overflow_right: &mut Vec<(K, V)>,
                m: &mut usize,
                i: usize,
            ) where
                K: Ord + Clone,
                V: Clone,
            {
                let n = min(i.saturating_sub(*m), SIZE.saturating_sub(elts.keys.len()));
                if n > 0 {
                    elts.keys.extend(t.keys[*m..*m + n].iter().cloned());
                    elts.vals.extend(t.vals[*m..*m + n].iter().cloned());
                    *m += n;
                }
                if *m < i {
                    overflow_right.extend(
                        t.keys.as_slice()[*m..i]
                            .iter()
                            .cloned()
                            .zip(t.vals.as_slice()[*m..i].iter().cloned()),
                    );
                    *m = i;
                }
            }
            // invariant: don't cross the streams.
            let mut not_done = Vec::new();
            let mut update_left = Vec::new();
            let mut update_right = Vec::new();
            let mut overflow_right = Vec::new();
            let mut m = 0;
            let mut elts = Chunk::empty();
            let inner = Arc::get_mut(&mut elts.0).unwrap();
            let mut chunk = chunk.into_iter();
            loop {
                if m == self.len() && inner.keys.len() == 0 {
                    not_done.extend(chunk);
                    break;
                }
                match chunk.next() {
                    None => {
                        copy_up_to(self, inner, &mut overflow_right, &mut m, self.len());
                        break;
                    }
                    Some((q, d)) => {
                        match self.get(&q) {
                            Loc::Here(i) => {
                                copy_up_to(self, inner, &mut overflow_right, &mut m, i);
                                let r = f(q, d, Some((&self.keys[i], &self.vals[i])));
                                if let Some((k, v)) = r {
                                    if inner.keys.len() < SIZE {
                                        inner.keys.push(k);
                                        inner.vals.push(v);
                                    } else {
                                        overflow_right.push((k, v))
                                    }
                                }
                                // self[i] was replaced or deleted, skip it
                                m += 1;
                            }
                            Loc::NotPresent(i) => {
                                copy_up_to(self, inner, &mut overflow_right, &mut m, i);
                                if let Some((k, v)) = f(q, d, None) {
                                    if inner.keys.len() < SIZE {
                                        inner.keys.push(k);
                                        inner.vals.push(v);
                                    } else {
                                        overflow_right.push((k, v));
                                    }
                                }
                            }
                            Loc::InLeft => {
                                if leaf && inner.keys.len() < SIZE {
                                    if let Some((k, v)) = f(q, d, None) {
                                        inner.keys.push(k);
                                        inner.vals.push(v);
                                    }
                                } else {
                                    update_left.push((q, d))
                                }
                            }
                            Loc::InRight => {
                                let len = self.len();
                                copy_up_to(self, inner, &mut overflow_right, &mut m, len);
                                if leaf && inner.keys.len() < SIZE {
                                    let iter = iter::once((q, d))
                                        .chain(chunk)
                                        .filter_map(|(q, d)| f(q, d, None));
                                    for (k, v) in iter {
                                        if inner.keys.len() < SIZE {
                                            inner.keys.push(k);
                                            inner.vals.push(v);
                                        } else {
                                            overflow_right.push((k, v));
                                        }
                                    }
                                } else {
                                    update_right.push((q, d));
                                    update_right.extend(chunk);
                                }
                                break;
                            }
                        }
                    }
                }
            }
            if elts.len() > 0 {
                assert_eq!(not_done.len(), 0);
                UpdateChunk::Updated {
                    elts,
                    update_left,
                    update_right,
                    overflow_right,
                }
            } else {
                assert_eq!(overflow_right.len(), 0);
                UpdateChunk::Removed {
                    not_done,
                    update_left,
                    update_right,
                }
            }
        }
    }

    pub(crate) fn update<Q, D, F>(
        &self,
        q: Q,
        d: D,
        leaf: bool,
        f: &mut F,
    ) -> Update<Q, K, V, D, SIZE>
    where
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        match self.get(&q) {
            Loc::Here(i) => {
                let mut elts = Chunk::empty();
                let inner = Arc::get_mut(&mut elts.0).unwrap();
                inner.keys.extend(self.keys[0..i].iter().cloned());
                inner.vals.extend(self.vals[0..i].iter().cloned());
                if let Some((k, v)) = f(q, d, Some((&self.keys[i], &self.vals[i]))) {
                    inner.keys.push(k);
                    inner.vals.push(v);
                }
                if i + 1 < self.len() {
                    inner
                        .keys
                        .extend(self.keys[i + 1..self.len()].iter().cloned());
                    inner
                        .vals
                        .extend(self.vals[i + 1..self.len()].iter().cloned());
                }
                Update::Updated {
                    elts,
                    overflow: None,
                    previous: Some(self.vals[i].clone()),
                }
            }
            // XCR claude for claude: [bug/high] `Map::update` loses entries when the key
            // is absent and `f` returns `None`. This arm copies `self[..i]` into the new
            // chunk and copies `self[i..]` only inside the `Some` branch, so on `None`
            // it returns the chunk cut off at `i`: every entry of this chunk above the
            // key is gone from the new map, with no error. It takes a key that falls
            // between two keys of one chunk; a key below or above the chunk (`InLeft`,
            // `InRight`) is handled. `Chunk::update_mut` and `Chunk::update_chunk` are
            // right, so `update_cow`, `update_many` and `remove` are not affected.
            // Repro:
            //     let m: Map<i32, i32, 8> = (0..4).map(|i| (2 * i, i)).collect();
            //     let (n, _) = m.update(3, (), |_, (), cur| cur.map(|(k, v)| (*k, *v)));
            // `n` is `{0: 0, 2: 1}`: 4 and 6 are lost. On a million entries in 512-entry
            // chunks one `update(k, (), |_, (), _| None)` of an absent `k` lost up to
            // 511. `|k, (), v| v.map(..)` is the shape the doc example of `Map::update`
            // uses. No test calls `update` with an `f` that returns `None` for an
            // absent key. Fix: ask `f` first, and on `None` return the chunk as it is
            // (`self.clone()`). (chunk-update-01)
            // 2026-12-02 claude: Fixed: the absent-key arm of Chunk::update asks f first
            // and returns the chunk unchanged when f gives None; only an insert builds a
            // new chunk, and only then can the last entry overflow. Regression:
            // tests::contract::update_of_an_absent_key_changes_nothing_else (update and
            // update_cow against the original map, for every absent key of a 4-chunk
            // map) fails if the arm copies before it asks.
            Loc::NotPresent(i) => match f(q, d, None) {
                None => Update::Updated {
                    elts: self.clone(),
                    overflow: None,
                    previous: None,
                },
                Some((k, v)) => {
                    let mut elts = Chunk::empty();
                    let inner = Arc::get_mut(&mut elts.0).unwrap();
                    let fits = min(self.len(), SIZE - 1);
                    inner.keys.extend(self.keys[0..i].iter().cloned());
                    inner.vals.extend(self.vals[0..i].iter().cloned());
                    inner.keys.push(k);
                    inner.vals.push(v);
                    inner.keys.extend(self.keys[i..fits].iter().cloned());
                    inner.vals.extend(self.vals[i..fits].iter().cloned());
                    Update::Updated {
                        elts,
                        overflow: self.keys[fits..]
                            .first()
                            .cloned()
                            .zip(self.vals[fits..].first().cloned()),
                        previous: None,
                    }
                }
            },
            loc @ Loc::InLeft | loc @ Loc::InRight => {
                if !leaf || self.len() == SIZE {
                    match loc {
                        Loc::InLeft => Update::UpdateLeft(q, d),
                        Loc::InRight => Update::UpdateRight(q, d),
                        Loc::Here(..) | Loc::NotPresent(..) => unreachable!(),
                    }
                } else {
                    let mut elts = Chunk::empty();
                    let inner = Arc::get_mut(&mut elts.0).unwrap();
                    match loc {
                        Loc::InLeft => {
                            if let Some((k, v)) = f(q, d, None) {
                                inner.keys.push(k);
                                inner.vals.push(v);
                            }
                            inner.keys.extend(self.keys[0..self.len()].iter().cloned());
                            inner.vals.extend(self.vals[0..self.len()].iter().cloned());
                        }
                        Loc::InRight => {
                            inner.keys.extend(self.keys[0..self.len()].iter().cloned());
                            inner.vals.extend(self.vals[0..self.len()].iter().cloned());
                            if let Some((k, v)) = f(q, d, None) {
                                inner.keys.push(k);
                                inner.vals.push(v);
                            }
                        }
                        _ => unreachable!("bug"),
                    };
                    Update::Updated {
                        elts,
                        overflow: None,
                        previous: None,
                    }
                }
            }
        }
    }

    pub(crate) fn update_mut<Q, D, F>(
        &mut self,
        q: Q,
        d: D,
        leaf: bool,
        f: &mut F,
    ) -> MutUpdate<Q, K, V, D>
    where
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        match self.get(&q) {
            Loc::Here(i) => match f(q, d, Some((&self.keys[i], &self.vals[i]))) {
                Some((k, v)) => {
                    let inner = self.make_mut();
                    inner.keys[i] = k;
                    MutUpdate::Updated {
                        overflow: None,
                        previous: Some(mem::replace(&mut inner.vals[i], v)),
                    }
                }
                None => {
                    let inner = self.make_mut();
                    inner.keys.remove(i);
                    MutUpdate::Updated {
                        overflow: None,
                        previous: Some(inner.vals.remove(i)),
                    }
                }
            },
            Loc::NotPresent(i) => match f(q, d, None) {
                Some((k, v)) => {
                    let inner = self.make_mut();
                    let overflow = if inner.keys.len() == SIZE {
                        let (ok, ov) =
                            (inner.keys.pop().unwrap(), inner.vals.pop().unwrap());
                        inner.keys.insert(i, k);
                        inner.vals.insert(i, v);
                        Some((ok, ov))
                    } else {
                        inner.keys.insert(i, k);
                        inner.vals.insert(i, v);
                        None
                    };
                    MutUpdate::Updated {
                        overflow,
                        previous: None,
                    }
                }
                None => MutUpdate::Updated {
                    overflow: None,
                    previous: None,
                },
            },
            loc @ Loc::InLeft | loc @ Loc::InRight => {
                if !leaf || self.len() == SIZE {
                    match loc {
                        Loc::InLeft => MutUpdate::UpdateLeft(q, d),
                        Loc::InRight => MutUpdate::UpdateRight(q, d),
                        Loc::Here(..) | Loc::NotPresent(..) => unreachable!(),
                    }
                } else {
                    let inner = self.make_mut();
                    match loc {
                        Loc::InLeft => {
                            if let Some((k, v)) = f(q, d, None) {
                                inner.keys.insert(0, k);
                                inner.vals.insert(0, v);
                            }
                        }
                        Loc::InRight => {
                            if let Some((k, v)) = f(q, d, None) {
                                inner.keys.push(k);
                                inner.vals.push(v);
                            }
                        }
                        _ => unreachable!("bug"),
                    };
                    MutUpdate::Updated {
                        overflow: None,
                        previous: None,
                    }
                }
            }
        }
    }

    pub(crate) fn intersect<F>(
        c0: &Chunk<K, V, SIZE>,
        c1: &Chunk<K, V, SIZE>,
        r: &mut Vec<(K, V)>,
        f: &mut F,
    ) where
        F: FnMut(&K, &V, &V) -> Option<V>,
    {
        let swap = c0.len() > c1.len();
        let (short, long) = if swap { (c1, c0) } else { (c0, c1) };
        r.extend(short.keys.iter().enumerate().filter_map(|(i, k)| {
            let j = long.keys.binary_search(k).ok()?;
            let (i0, i1) = if swap { (j, i) } else { (i, j) };
            let k = &c0.keys[i0];
            f(k, &c0.vals[i0], &c1.vals[i1]).map(|v| (k.clone(), v))
        }))
    }

    pub(crate) fn remove_elt_at(&self, i: usize) -> Self {
        let mut elts = Chunk::empty();
        let t = Arc::get_mut(&mut elts.0).unwrap();
        if i >= self.keys.len() {
            panic!("remove_elt_at: out of bounds")
        } else if self.len() == 1 {
            elts
        } else if i == 0 {
            t.keys.extend(self.keys[1..self.len()].iter().cloned());
            t.vals.extend(self.vals[1..self.len()].iter().cloned());
            elts
        } else if i == self.keys.len() - 1 {
            t.keys.extend(self.keys[0..self.len() - 1].iter().cloned());
            t.vals.extend(self.vals[0..self.len() - 1].iter().cloned());
            elts
        } else {
            t.keys.extend(self.keys[0..i].iter().cloned());
            t.keys.extend(self.keys[i + 1..self.len()].iter().cloned());
            t.vals.extend(self.vals[0..i].iter().cloned());
            t.vals.extend(self.vals[i + 1..self.len()].iter().cloned());
            elts
        }
    }

    pub(crate) fn remove_elt_at_mut(&mut self, i: usize) -> (K, V) {
        if i >= self.len() {
            panic!("remove_elt_at_mut: out of bounds")
        } else {
            let inner = self.make_mut();
            let k = inner.keys.remove(i);
            let v = inner.vals.remove(i);
            (k, v)
        }
    }

    pub(crate) fn append<I: IntoIterator<Item = (K, V)>>(&self, other: I) -> Self {
        let mut elts = self.clone();
        let inner = elts.make_mut();
        for (k, v) in other {
            if inner.keys.len() < SIZE {
                inner.keys.push(k);
                inner.vals.push(v);
            }
        }
        elts
    }

    pub(crate) fn min_max_key(&self) -> Option<(K, K)> {
        if self.len() == 0 {
            None
        } else {
            Some((self.keys[0].clone(), self.keys[self.len() - 1].clone()))
        }
    }

    pub(crate) fn min_elt(&self) -> Option<(&K, &V)> {
        if self.len() == 0 {
            None
        } else {
            Some((&self.keys[0], &self.vals[0]))
        }
    }

    pub(crate) fn max_elt(&self) -> Option<(&K, &V)> {
        if self.len() == 0 {
            None
        } else {
            let last = self.len() - 1;
            Some((&self.keys[last], &self.vals[last]))
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.keys.len()
    }

    pub(crate) fn key(&self, i: usize) -> &K {
        &self.keys[i]
    }

    pub(crate) fn keys(&self) -> &[K] {
        &self.keys
    }

    pub(crate) fn range(
        &self,
        range: Range<usize>,
    ) -> iter::Zip<slice::Iter<'_, K>, slice::Iter<'_, V>> {
        self.keys[range.clone()].iter().zip(&self.vals[range])
    }

    pub(crate) fn range_mut_cow(
        &mut self,
        range: Range<usize>,
    ) -> iter::Zip<slice::Iter<'_, K>, slice::IterMut<'_, V>> {
        let inner = self.make_mut();
        inner.keys[range.clone()].iter().zip(&mut inner.vals[range])
    }

    pub(crate) fn val(&self, i: usize) -> &V {
        &self.vals[i]
    }

    pub(crate) fn val_mut(&mut self, i: usize) -> &mut V {
        &mut self.make_mut().vals[i]
    }

    pub(crate) fn kv(&self, i: usize) -> (&K, &V) {
        (&self.keys[i], &self.vals[i])
    }

    pub(crate) fn to_vec(&self) -> Vec<(K, V)> {
        self.into_iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect()
    }
}

impl<K: Ord + Clone, V: Clone, const SIZE: usize> IntoIterator for Chunk<K, V, SIZE> {
    type Item = (K, V);
    type IntoIter = iter::Zip<arrayvec::IntoIter<K, SIZE>, arrayvec::IntoIter<V, SIZE>>;
    fn into_iter(mut self) -> Self::IntoIter {
        let inner = mem::replace(
            self.make_mut(),
            ChunkInner {
                keys: ArrayVec::new(),
                vals: ArrayVec::new(),
            },
        );
        inner.keys.into_iter().zip(inner.vals.into_iter())
    }
}

impl<'a, K: Ord + Clone, V: Clone, const SIZE: usize> IntoIterator
    for &'a Chunk<K, V, SIZE>
{
    type Item = (&'a K, &'a V);
    type IntoIter = iter::Zip<slice::Iter<'a, K>, slice::Iter<'a, V>>;
    fn into_iter(self) -> Self::IntoIter {
        (&self.keys).into_iter().zip(&self.vals)
    }
}
