use arcstr::ArcStr;
use netidx_value::Value;
use rand::Rng;
use smallvec::SmallVec;
use std::{
    cmp::Ordering,
    collections::HashSet,
    hash::{Hash, Hasher},
    iter::FromIterator,
    mem,
    sync::{mpsc::channel, Arc},
    thread,
    time::Duration,
};
use trashpit::{Gc, GcMutex, Trace};

pub(crate) const STRSIZE: usize = 32;

pub(crate) trait Rand: Sized {
    fn rand<R: Rng>(r: &mut R) -> Self;
}

impl<T: Rand, U: Rand> Rand for (T, U) {
    fn rand<R: Rng>(r: &mut R) -> Self {
        (T::rand(r), U::rand(r))
    }
}

impl Rand for SmallVec<[u8; STRSIZE]> {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let mut v = SmallVec::<[u8; STRSIZE]>::new();
        for _ in 0..STRSIZE {
            v.push(r.gen())
        }
        v
    }
}

impl Rand for String {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let mut s = String::new();
        for _ in 0..STRSIZE {
            s.push(r.gen())
        }
        s
    }
}

impl Rand for ArcStr {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let mut s = String::new();
        for _ in 0..STRSIZE {
            s.push(r.gen())
        }
        ArcStr::from(&s)
    }
}

impl Rand for Vec<u8> {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let mut s: Vec<u8> = Vec::with_capacity(STRSIZE);
        for _ in 0..STRSIZE {
            s.push(r.gen())
        }
        s
    }
}

impl Rand for Arc<str> {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let s = <String as Rand>::rand(r);
        Arc::from(s.as_str())
    }
}

impl<T: Rand> Rand for Arc<T> {
    fn rand<R: Rng>(r: &mut R) -> Self {
        Arc::new(<T as Rand>::rand(r))
    }
}

impl Rand for i32 {
    fn rand<R: Rng>(r: &mut R) -> Self {
        r.gen()
    }
}

impl Rand for usize {
    fn rand<R: Rng>(r: &mut R) -> Self {
        r.gen()
    }
}

impl Rand for Value {
    fn rand<R: Rng>(r: &mut R) -> Self {
        /*
        if r.gen_bool(0.50) {
            Value::String(ArcStr::rand(r))
        } else {
            Value::I64(r.gen())
        }
        */
        Value::String(ArcStr::rand(r))
    }
}

/// `MAY_CYCLE == true` integer-sized value (runtime-acyclic unless `Cycle` is
/// constructed), isolating dynamic `ACYCLIC` tracking overhead without string
/// comparison noise.
#[derive(Clone, Trace)]
pub(crate) enum DynUsize {
    Int(usize),
    #[allow(dead_code)]
    Cycle(Gc<GcMutex<Option<DynUsize>>>),
}

impl DynUsize {
    #[inline]
    fn key(&self) -> (u8, usize) {
        match self {
            DynUsize::Int(n) => (0, *n),
            DynUsize::Cycle(g) => (1, Gc::as_ptr(g) as usize),
        }
    }
}

impl PartialEq for DynUsize {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for DynUsize {}
impl PartialOrd for DynUsize {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for DynUsize {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().cmp(&other.key())
    }
}
impl Hash for DynUsize {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}
impl Rand for DynUsize {
    fn rand<R: Rng>(r: &mut R) -> Self {
        DynUsize::Int(r.gen())
    }
}

/// `MAY_CYCLE == true` string-holding enum modeled on `netidx_value::Value`
/// (runtime-acyclic unless `Cycle` is constructed).
#[derive(Clone, Trace)]
pub(crate) enum DynVal {
    Str(ArcStr),
    #[allow(dead_code)]
    Cycle(Gc<GcMutex<Option<DynVal>>>),
}

impl PartialEq for DynVal {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for DynVal {}
impl PartialOrd for DynVal {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for DynVal {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (DynVal::Str(a), DynVal::Str(b)) => a.cmp(b),
            (DynVal::Str(_), DynVal::Cycle(_)) => Ordering::Less,
            (DynVal::Cycle(_), DynVal::Str(_)) => Ordering::Greater,
            (DynVal::Cycle(a), DynVal::Cycle(b)) => {
                (Gc::as_ptr(a) as usize).cmp(&(Gc::as_ptr(b) as usize))
            }
        }
    }
}
impl Hash for DynVal {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            DynVal::Str(s) => {
                0u8.hash(state);
                s.hash(state);
            }
            DynVal::Cycle(g) => {
                1u8.hash(state);
                (Gc::as_ptr(g) as usize).hash(state);
            }
        }
    }
}
impl Rand for DynVal {
    fn rand<R: Rng>(r: &mut R) -> Self {
        DynVal::Str(ArcStr::rand(r))
    }
}

pub(crate) fn random<T: Rand>() -> T {
    let mut rng = rand::thread_rng();
    T::rand(&mut rng)
}

pub(crate) fn randvec<T>(n: usize, len: usize) -> Vec<T>
where
    T: Ord + Clone + Hash + Rand + Send + 'static,
{
    let csize = len / n;
    let (tx, rx) = channel();
    for _ in 0..n - 1 {
        let tx = tx.clone();
        thread::spawn(move || {
            let mut v: HashSet<T> = HashSet::with_capacity(csize);
            while v.len() < csize {
                v.insert(random());
            }
            tx.send(v).unwrap()
        });
    }
    mem::drop(tx);
    let mut v: HashSet<T> = HashSet::with_capacity(len);
    while v.len() < csize {
        v.insert(random());
    }
    while let Ok(c) = rx.recv() {
        v.extend(c.into_iter())
    }
    while v.len() < len {
        v.insert(random());
    }
    Vec::from_iter(v.into_iter())
}

#[allow(dead_code)]
pub(crate) fn to_ms(t: Duration) -> u64 {
    t.as_secs() * 1000 + ((t.subsec_nanos() / 1000000) as u64)
}

#[allow(dead_code)]
pub(crate) fn to_us(t: Duration) -> u64 {
    t.as_secs() * 1000000 + ((t.subsec_nanos() / 1000) as u64)
}

pub(crate) fn to_ns(t: Duration) -> u64 {
    t.as_secs() * 1000000000 + (t.subsec_nanos() as u64)
}

pub(crate) fn to_ns_per(t: Duration, n: usize) -> f64 {
    (to_ns(t) as f64) / (n as f64)
}
