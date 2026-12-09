#[cfg(feature = "gc")]
use crate::ptr::GcMode;
use crate::ptr::{AcyclicGuardToken, PtrAlloc, PtrMode, SharedPtr, SharedPtrAlloc};
use alloc::vec::Vec;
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
    local::{insert_raw, try_take},
    Discriminant, IsoPoolable, Poolable,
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
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
> {
    UpdateLeft(Vec<(Q, D)>),
    UpdateRight(Vec<(Q, D)>),
    Updated {
        elts: Chunk<K, V, P, SIZE>,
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

pub(crate) enum Update<
    Q: Ord,
    K: Ord + Clone + Borrow<Q>,
    V: Clone,
    D,
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
> {
    UpdateLeft(Q, D),
    UpdateRight(Q, D),
    Updated {
        elts: Chunk<K, V, P, SIZE>,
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

#[repr(C)]
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct ChunkInner<K, V, const SIZE: usize> {
    keys: ArrayVec<K, SIZE>,
    vals: ArrayVec<V, SIZE>,
}

#[cfg(feature = "gc")]
unsafe impl<K: trashpit::Trace, V: trashpit::Trace, const SIZE: usize> trashpit::Trace
    for ChunkInner<K, V, SIZE>
{
    const MAY_CYCLE: bool = K::MAY_CYCLE || V::MAY_CYCLE;

    #[inline]
    fn is_acyclic(&self) -> bool {
        !Self::MAY_CYCLE || (self.keys.is_acyclic() && self.vals.is_acyclic())
    }

    #[inline]
    fn trace(&self, visitor: &mut trashpit::Visitor<'_>) -> trashpit::TraceResult {
        if !Self::MAY_CYCLE {
            return Ok(());
        }
        self.keys.trace(visitor)?;
        self.vals.trace(visitor)
    }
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
#[repr(transparent)]
pub(crate) struct Chunk<
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
>(ManuallyDrop<P::ChunkPtr>);

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for Chunk<K, V, P, SIZE>
{
    #[inline]
    fn clone(&self) -> Self {
        Self(ManuallyDrop::new((*self.0).clone()))
    }
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Poolable
    for Chunk<K, V, P, SIZE>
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
    IsoPoolable for Chunk<K, V, P, SIZE>
{
    const DISCRIMINANT: Option<Discriminant> =
        Discriminant::new_p2_size::<K, V, SIZE>(P::CHUNK_POOL_LOC);
}

#[cfg(feature = "pool")]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Drop
    for Chunk<K, V, P, SIZE>
{
    fn drop(&mut self) {
        // an ordinary local: if `reset` unwinds, this drops what it did not reach
        let mut ptr = unsafe { ManuallyDrop::take(&mut self.0) };
        let empty = {
            if let Some((inner, guard)) = ptr.ptr_get_mut_acyclic() {
                inner.reset();
                unsafe { guard.keep_acyclic() };
                true
            } else {
                false
            }
        };
        if empty {
            if let Some(mut t) = unsafe { insert_raw(Self(ManuallyDrop::new(ptr))) } {
                unsafe { ManuallyDrop::drop(&mut t.0) };
                mem::forget(t); // don't call ourselves recursively
            }
        }
    }
}

#[cfg(not(feature = "pool"))]
#[repr(transparent)]
pub(crate) struct Chunk<
    K: Ord + Clone,
    V: Clone,
    P: PtrMode<K, V, SIZE>,
    const SIZE: usize,
>(P::ChunkPtr);

#[cfg(not(feature = "pool"))]
impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Clone
    for Chunk<K, V, P, SIZE>
{
    #[inline]
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

#[cfg(feature = "gc")]
unsafe impl<K, V, const SIZE: usize> trashpit::Trace for Chunk<K, V, GcMode, SIZE>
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

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> PartialEq
    for Chunk<K, V, P, SIZE>
where
    V: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Eq
    for Chunk<K, V, P, SIZE>
where
    V: Eq,
{
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> PartialOrd
    for Chunk<K, V, P, SIZE>
where
    V: PartialOrd,
{
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        (**self).partial_cmp(&**other)
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Ord
    for Chunk<K, V, P, SIZE>
where
    V: Ord,
{
    fn cmp(&self, other: &Self) -> Ordering {
        (**self).cmp(&**other)
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Deref
    for Chunk<K, V, P, SIZE>
{
    type Target = ChunkInner<K, V, SIZE>;

    fn deref(&self) -> &Self::Target {
        &*self.0
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> Debug
    for Chunk<K, V, P, SIZE>
where
    K: Debug,
    V: Debug,
{
    fn fmt(&self, f: &mut Formatter) -> fmt::Result {
        f.debug_map().entries(self.into_iter()).finish()
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrAlloc<K, V, SIZE>, const SIZE: usize>
    Chunk<K, V, P, SIZE>
{
    pub(crate) fn singleton(k: K, v: V) -> Self {
        let acyclic = P::kv_is_acyclic(&k, &v);
        let mut t = Self::empty();
        {
            let (inner, guard) = t.0.ptr_get_mut_acyclic().unwrap();
            inner.keys.push(k);
            inner.vals.push(v);
            if acyclic {
                unsafe { guard.keep_acyclic() };
            }
        }
        t
    }

    #[cfg(feature = "pool")]
    fn empty_with_acyclic(acyclic: bool) -> Self {
        let mut t: Self = try_take::<Self>().unwrap_or_else(|| {
            Self(ManuallyDrop::new(P::ChunkPtr::ptr_new(ChunkInner::new())))
        });
        unsafe { t.0.ptr_set_acyclic(acyclic) };
        t
    }

    #[cfg(feature = "pool")]
    #[cold]
    #[inline(never)]
    fn clone_unique_acyclic(&mut self) {
        let was = self.0.ptr_is_acyclic();
        let mut ni = Self::empty_with_acyclic(was);
        {
            let (inner, guard) = ni.0.ptr_get_mut_acyclic().unwrap();
            *inner = (**self.0).clone();
            unsafe { guard.keep_acyclic() };
        }
        *self = ni;
    }

    #[cfg(feature = "pool")]
    #[inline]
    fn make_mut_acyclic(
        &mut self,
    ) -> (
        &mut ChunkInner<K, V, SIZE>,
        <P::ChunkPtr as SharedPtr<ChunkInner<K, V, SIZE>>>::AcyclicGuard<'_>,
    ) {
        let ptr: *mut P::ChunkPtr = &mut *self.0;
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
        &mut ChunkInner<K, V, SIZE>,
        <P::ChunkPtr as SharedPtr<ChunkInner<K, V, SIZE>>>::AcyclicGuard<'_>,
    ) {
        self.0.ptr_make_mut_acyclic()
    }

    #[cfg(feature = "pool")]
    fn make_mut<'a>(&'a mut self) -> &'a mut ChunkInner<K, V, SIZE> {
        let ptr: *mut P::ChunkPtr = &mut *self.0;
        if let Some(i) = unsafe { (*ptr).ptr_get_mut() } {
            return i;
        }
        let mut ni = Self::empty_with_acyclic(false);
        *ni.0.ptr_get_mut().unwrap() = (**self.0).clone();
        *self = ni;
        (*self.0).ptr_get_mut().unwrap()
    }

    #[cfg(not(feature = "pool"))]
    fn make_mut<'a>(&'a mut self) -> &'a mut ChunkInner<K, V, SIZE> {
        self.0.ptr_make_mut()
    }

    #[cfg(feature = "pool")]
    pub(crate) fn empty() -> Self {
        Self::empty_with_acyclic(true)
    }

    #[cfg(not(feature = "pool"))]
    pub(crate) fn empty() -> Self {
        Self(P::ChunkPtr::ptr_new(ChunkInner {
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
        let mut t = Self::empty();
        let inner = t.0.ptr_get_mut().unwrap();
        for (k, v) in chunk.into_iter().filter_map(|(q, d)| f(q, d, None)) {
            inner.keys.push(k);
            inner.vals.push(v);
        }
        t.0.ptr_refresh_acyclic();
        t
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
    Chunk<K, V, P, SIZE>
{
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

    // where an update of `k` goes: a leaf with room takes a key beyond its ends
    fn slot<Q: Ord>(&self, k: &Q, leaf: bool) -> Loc
    where
        K: Borrow<Q>,
    {
        match self.get(k) {
            Loc::InLeft if leaf && self.len() < SIZE => Loc::NotPresent(0),
            Loc::InRight if leaf && self.len() < SIZE => Loc::NotPresent(self.len()),
            loc => loc,
        }
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrAlloc<K, V, SIZE>, const SIZE: usize>
    Chunk<K, V, P, SIZE>
{
    // invariant: chunk is sorted and deduped
    pub(crate) fn update_chunk<Q, D, F>(
        &self,
        chunk: Vec<(Q, D)>,
        leaf: bool,
        f: &mut F,
    ) -> UpdateChunk<Q, K, V, D, P, SIZE>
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
            let mut elts = Self::empty();
            let inner = elts.0.ptr_get_mut().unwrap();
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
            elts.0.ptr_refresh_acyclic();
            UpdateChunk::Updated {
                elts,
                update_left: Vec::new(),
                update_right: Vec::new(),
                overflow_right,
            }
        } else {
            #[inline(always)]
            fn copy_up_to<K, V, P, const SIZE: usize>(
                t: &Chunk<K, V, P, SIZE>,
                elts: &mut ChunkInner<K, V, SIZE>,
                overflow_right: &mut Vec<(K, V)>,
                m: &mut usize,
                i: usize,
            ) where
                K: Ord + Clone,
                V: Clone,
                P: PtrMode<K, V, SIZE>,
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
            let mut elts = Self::empty();
            let inner = elts.0.ptr_get_mut().unwrap();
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
                                m = m.max(i + 1);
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
                elts.0.ptr_refresh_acyclic();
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
    ) -> Update<Q, K, V, D, P, SIZE>
    where
        Q: Ord,
        K: Borrow<Q>,
        F: FnMut(Q, D, Option<(&K, &V)>) -> Option<(K, V)>,
    {
        match self.slot(&q, leaf) {
            Loc::Here(i) => {
                let res = f(q, d, Some((&self.keys[i], &self.vals[i])));
                let was = self.0.ptr_is_acyclic();
                let ok =
                    was && res.as_ref().map_or(true, |(k, v)| P::kv_is_acyclic(k, v));
                let mut elts = Self::empty();
                {
                    let (inner, guard) = elts.0.ptr_get_mut_acyclic().unwrap();
                    inner.keys.extend(self.keys[0..i].iter().cloned());
                    inner.vals.extend(self.vals[0..i].iter().cloned());
                    if let Some((k, v)) = res {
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
                    if ok {
                        unsafe { guard.keep_acyclic() };
                    }
                }
                if !was {
                    elts.0.ptr_refresh_acyclic();
                }
                Update::Updated {
                    elts,
                    overflow: None,
                    previous: Some(self.vals[i].clone()),
                }
            }
            Loc::NotPresent(i) => match f(q, d, None) {
                None => Update::Updated {
                    elts: self.clone(),
                    overflow: None,
                    previous: None,
                },
                Some((k, v)) if i == SIZE => Update::Updated {
                    elts: self.clone(),
                    overflow: Some((k, v)),
                    previous: None,
                },
                Some((k, v)) => {
                    let was = self.0.ptr_is_acyclic();
                    let ok = was && P::kv_is_acyclic(&k, &v);
                    let mut elts = Self::empty();
                    let fits = min(self.len(), SIZE - 1);
                    {
                        let (inner, guard) = elts.0.ptr_get_mut_acyclic().unwrap();
                        inner.keys.extend(self.keys[0..i].iter().cloned());
                        inner.vals.extend(self.vals[0..i].iter().cloned());
                        inner.keys.push(k);
                        inner.vals.push(v);
                        inner.keys.extend(self.keys[i..fits].iter().cloned());
                        inner.vals.extend(self.vals[i..fits].iter().cloned());
                        if ok {
                            unsafe { guard.keep_acyclic() };
                        }
                    }
                    if !was {
                        elts.0.ptr_refresh_acyclic();
                    }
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
            Loc::InLeft => Update::UpdateLeft(q, d),
            Loc::InRight => Update::UpdateRight(q, d),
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
        match self.slot(&q, leaf) {
            Loc::Here(i) => match f(q, d, Some((&self.keys[i], &self.vals[i]))) {
                Some((k, v)) => {
                    let kv_ok = P::kv_is_acyclic(&k, &v);
                    let was = self.is_acyclic_fast();
                    let prev = {
                        let (inner, guard) = self.make_mut_acyclic();
                        inner.keys[i] = k;
                        let prev = mem::replace(&mut inner.vals[i], v);
                        if kv_ok {
                            unsafe { guard.keep_acyclic() };
                        }
                        prev
                    };
                    if !was && kv_ok {
                        self.refresh_acyclic();
                    }
                    MutUpdate::Updated {
                        overflow: None,
                        previous: Some(prev),
                    }
                }
                None => {
                    let was = self.is_acyclic_fast();
                    let prev = {
                        let (inner, guard) = self.make_mut_acyclic();
                        inner.keys.remove(i);
                        let prev = inner.vals.remove(i);
                        unsafe { guard.keep_acyclic() };
                        prev
                    };
                    if !was {
                        self.refresh_acyclic();
                    }
                    MutUpdate::Updated {
                        overflow: None,
                        previous: Some(prev),
                    }
                }
            },
            Loc::NotPresent(i) => match f(q, d, None) {
                Some((k, v)) if i == SIZE => MutUpdate::Updated {
                    overflow: Some((k, v)),
                    previous: None,
                },
                Some((k, v)) => {
                    let kv_ok = P::kv_is_acyclic(&k, &v);
                    let was = self.is_acyclic_fast();
                    let overflow = {
                        let (inner, guard) = self.make_mut_acyclic();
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
                        if kv_ok {
                            unsafe { guard.keep_acyclic() };
                        }
                        overflow
                    };
                    if !was && kv_ok {
                        self.refresh_acyclic();
                    }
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
            Loc::InLeft => MutUpdate::UpdateLeft(q, d),
            Loc::InRight => MutUpdate::UpdateRight(q, d),
        }
    }

    pub(crate) fn intersect<F>(
        c0: &Chunk<K, V, P, SIZE>,
        c1: &Chunk<K, V, P, SIZE>,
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
        if i >= self.keys.len() {
            panic!("remove_elt_at: out of bounds")
        }
        let mut elts = Self::empty();
        if self.len() == 1 {
            return elts;
        }
        let was = self.0.ptr_is_acyclic();
        {
            let (t, guard) = elts.0.ptr_get_mut_acyclic().unwrap();
            if i == 0 {
                t.keys.extend(self.keys[1..self.len()].iter().cloned());
                t.vals.extend(self.vals[1..self.len()].iter().cloned());
            } else if i == self.keys.len() - 1 {
                t.keys.extend(self.keys[0..self.len() - 1].iter().cloned());
                t.vals.extend(self.vals[0..self.len() - 1].iter().cloned());
            } else {
                t.keys.extend(self.keys[0..i].iter().cloned());
                t.keys.extend(self.keys[i + 1..self.len()].iter().cloned());
                t.vals.extend(self.vals[0..i].iter().cloned());
                t.vals.extend(self.vals[i + 1..self.len()].iter().cloned());
            }
            if was {
                unsafe { guard.keep_acyclic() };
            }
        }
        if !was {
            elts.0.ptr_refresh_acyclic();
        }
        elts
    }

    pub(crate) fn remove_elt_at_mut(&mut self, i: usize) -> (K, V) {
        if i >= self.len() {
            panic!("remove_elt_at_mut: out of bounds")
        } else {
            let was = self.is_acyclic_fast();
            let kv = {
                let (inner, guard) = self.make_mut_acyclic();
                let k = inner.keys.remove(i);
                let v = inner.vals.remove(i);
                unsafe { guard.keep_acyclic() };
                (k, v)
            };
            if !was {
                self.refresh_acyclic();
            }
            kv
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
        elts.0.ptr_refresh_acyclic();
        elts
    }

    pub(crate) fn range_mut_cow(
        &mut self,
        range: Range<usize>,
    ) -> iter::Zip<slice::Iter<'_, K>, slice::IterMut<'_, V>> {
        let inner = self.make_mut();
        inner.keys[range.clone()].iter().zip(&mut inner.vals[range])
    }

    pub(crate) fn val_mut(&mut self, i: usize) -> &mut V {
        &mut self.make_mut().vals[i]
    }
}

impl<K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize>
    Chunk<K, V, P, SIZE>
{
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

    #[inline(always)]
    pub(crate) fn is_acyclic_fast(&self) -> bool {
        self.0.ptr_is_acyclic()
    }

    #[inline]
    pub(crate) fn refresh_acyclic(&mut self) {
        self.0.ptr_refresh_acyclic();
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

    pub(crate) fn val(&self, i: usize) -> &V {
        &self.vals[i]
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

impl<K: Ord + Clone, V: Clone, P: PtrAlloc<K, V, SIZE>, const SIZE: usize> IntoIterator
    for Chunk<K, V, P, SIZE>
{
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

impl<'a, K: Ord + Clone, V: Clone, P: PtrMode<K, V, SIZE>, const SIZE: usize> IntoIterator
    for &'a Chunk<K, V, P, SIZE>
{
    type Item = (&'a K, &'a V);
    type IntoIter = iter::Zip<slice::Iter<'a, K>, slice::Iter<'a, V>>;
    fn into_iter(self) -> Self::IntoIter {
        (&self.keys).into_iter().zip(&self.vals)
    }
}
