mod utils;
use crate::utils::{DynUsize, DynVal, Rand};
use arcstr::ArcStr;
use immutable_chunkmap::{
    map::{ChunkMap, DEFAULT_SIZE},
    ptr::{ArcMode, GcMode, PtrAlloc, RcMode},
};
use netidx_value::Value;
use rand::{thread_rng, Rng};
use std::{
    borrow::Borrow,
    cmp::{max, min},
    collections::{BTreeMap, HashMap},
    env,
    hash::Hash,
    hint::black_box,
    iter::FromIterator,
    marker::PhantomData,
    mem,
    sync::{mpsc::channel, Arc, RwLock},
    thread,
    time::{Duration, Instant},
};

const MIN_ITER: usize = 1000000;
const MAX_ADD: usize = 100_000;

trait Collection<K, V> {
    fn new() -> Self;
    fn insert_many(&mut self, chunk: Vec<(K, V)>);
    fn insert(&mut self, k: K, v: V) -> Option<V>;
    fn remove<Q>(&mut self, k: &Q) -> Option<V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>;
    fn get<Q>(&self, k: &Q) -> Option<&V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>;
    fn merge_into(&mut self, from: Self);
    fn len(&self) -> usize;
}

fn chunk<K, V>(keys: &Vec<K>, vals: &Vec<V>, denom: usize) -> Vec<Vec<(K, V)>>
where
    K: Clone,
    V: Clone,
{
    let csize = max(1, keys.len() / denom);
    let mut chunks = vec![];
    let mut cur = vec![];
    for (k, v) in keys.into_iter().zip(vals.into_iter()) {
        cur.push((k.clone(), v.clone()));
        if cur.len() >= csize {
            chunks.push(mem::replace(&mut cur, vec![]));
        }
    }
    if cur.len() > 0 {
        chunks.push(cur);
    }
    chunks
}

#[derive(Clone)]
struct Bench<C, K, V>(Arc<RwLock<C>>, PhantomData<K>, PhantomData<V>);

impl<C, K, V> Bench<C, K, V>
where
    K: Hash + Ord + Clone + Rand + Send + Sync + 'static,
    V: Hash + Ord + Clone + Rand + Send + Sync + 'static,
    C: Collection<K, V> + Send + Sync + 'static,
{
    fn bench_insert_many(keys: &Vec<K>, vals: &Vec<V>) -> (Self, Duration) {
        let mut m = C::new();
        let chunks = chunk(keys, vals, 100);
        let begin = Instant::now();
        for chunk in chunks {
            black_box(&mut m).insert_many(black_box(chunk));
        }
        (
            Bench(Arc::new(RwLock::new(m)), PhantomData, PhantomData),
            begin.elapsed(),
        )
    }

    fn bench_insert_many_par(keys: &Vec<K>, vals: &Vec<V>, n: usize) -> (Self, Duration) {
        let mut chunks = chunk(keys, vals, n);
        let len = chunks.len();
        let (tx, rx) = channel();
        let begin = Instant::now();
        let mine = chunks.pop().unwrap();
        for chunk in chunks {
            let tx = tx.clone();
            thread::spawn(move || {
                let mut t = C::new();
                black_box(&mut t).insert_many(black_box(chunk));
                tx.send(t).unwrap();
            });
        }
        mem::drop(tx);
        let mut t = C::new();
        let mut i = 0;
        black_box(&mut t).insert_many(black_box(mine));
        while let Ok(part) = rx.recv() {
            black_box(&mut t).merge_into(black_box(part));
            i += 1;
        }
        assert_eq!(i, len - 1);
        assert_eq!(t.len(), keys.len());
        (
            Bench(Arc::new(RwLock::new(t)), PhantomData, PhantomData),
            begin.elapsed(),
        )
    }

    fn bench_remove(&self, keys: &Arc<Vec<K>>) -> Duration {
        let begin = Instant::now();
        let mut m = self.0.write().unwrap();
        for i in 0..(min(keys.len() / 10, MAX_ADD)) {
            black_box(&mut m).remove(black_box(&keys[i])).unwrap();
        }
        begin.elapsed()
    }

    fn bench_insert(&self, keys: &Vec<K>, vals: &Vec<V>) -> Duration {
        let len = min(keys.len() / 10, MAX_ADD);
        let chunk = keys[0..len]
            .into_iter()
            .zip(vals[0..len].into_iter())
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect::<Vec<_>>();
        let mut m = self.0.write().unwrap();
        let begin = Instant::now();
        for (k, v) in chunk {
            black_box(&mut m).insert(black_box(k), black_box(v));
        }
        begin.elapsed()
    }

    fn bench_get(&self, keys: &Arc<Vec<K>>, n: usize) -> Duration {
        let begin = Instant::now();
        let iter = max(MIN_ITER, keys.len());
        let mut threads = vec![];
        for n in 0..n {
            let (m, keys) = (self.0.clone(), keys.clone());
            threads.push(thread::spawn(move || {
                let m = m.read().unwrap();
                let mut r = 0;
                while r < iter {
                    let mut j = n;
                    while j < keys.len() && r < iter {
                        black_box(&m).get(black_box(&keys[j])).unwrap();
                        j += n;
                        r += 1;
                    }
                }
            }))
        }
        for th in threads {
            th.join().unwrap();
        }
        begin.elapsed()
    }

    fn bench_get_seq(&self, keys: &Arc<Vec<K>>) -> Duration {
        let begin = Instant::now();
        let m = self.0.read().unwrap();
        let mut i = 0;
        while i < MIN_ITER {
            for k in keys.iter() {
                i += 1;
                black_box(&m).get(black_box(k)).unwrap();
            }
        }
        begin.elapsed()
    }

    pub(crate) fn run(size: usize) {
        let n = num_cpus::get();
        let keys = Arc::new(utils::randvec::<K>(n, size));
        let vals = Arc::new(utils::randvec::<V>(n, size));
        // warmup
        let (wm, _) = Self::bench_insert_many_par(&*keys, &*vals, n);
        // fragment the heap
        wm.bench_remove(&Arc::new(
            keys.iter()
                .filter_map(|k| {
                    if thread_rng().gen_bool(0.5) {
                        Some(k.clone())
                    } else {
                        None
                    }
                })
                .collect::<Vec<_>>(),
        ));
        // benchmark
        let (m, insertmp) = Self::bench_insert_many_par(&*keys, &*vals, n);
        let rm = m.bench_remove(&keys);
        let insert = m.bench_insert(&*keys, &*vals);
        let (m, insertm) = Self::bench_insert_many(&*keys, &*vals);
        let get_par = m.bench_get(&keys, n);
        let get = m.bench_get_seq(&keys);
        let iter = max(MIN_ITER, size);
        let iterp = max(MIN_ITER * n, size * n);
        println!(
            "{},{:.0},{:.0},{:.0},{:.0},{:.2},{:.0}",
            size,
            utils::to_ns_per(insert, min(size / 10, MAX_ADD)),
            utils::to_ns_per(insertm, size),
            utils::to_ns_per(insertmp, size),
            utils::to_ns_per(get, iter),
            utils::to_ns_per(get_par, iterp),
            utils::to_ns_per(rm, min(size / 10, MAX_ADD))
        );
    }
}

impl<K, V> Collection<K, V> for HashMap<K, V>
where
    K: Hash + Ord + Clone + Rand + Send + Sync,
    V: Hash + Ord + Clone + Rand + Send + Sync,
{
    fn new() -> Self {
        HashMap::new()
    }
    fn insert_many(&mut self, chunk: Vec<(K, V)>) {
        for (k, v) in chunk {
            self.insert(k, v);
        }
    }
    fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.insert(k, v)
    }
    fn remove<Q>(&mut self, k: &Q) -> Option<V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>,
    {
        self.remove(k)
    }
    fn get<Q>(&self, k: &Q) -> Option<&V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>,
    {
        self.get(k)
    }
    fn merge_into(&mut self, other: HashMap<K, V>) {
        self.extend(other.into_iter());
    }
    fn len(&self) -> usize {
        self.len()
    }
}

impl<K, V> Collection<K, V> for BTreeMap<K, V>
where
    K: Hash + Ord + Clone + Rand + Send + Sync,
    V: Hash + Ord + Clone + Rand + Send + Sync,
{
    fn new() -> Self {
        BTreeMap::new()
    }
    fn insert_many(&mut self, chunk: Vec<(K, V)>) {
        for (k, v) in chunk {
            self.insert(k, v);
        }
    }
    fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.insert(k, v)
    }
    fn remove<Q>(&mut self, k: &Q) -> Option<V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>,
    {
        self.remove(k)
    }
    fn get<Q>(&self, k: &Q) -> Option<&V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>,
    {
        self.get(k)
    }
    fn merge_into(&mut self, other: BTreeMap<K, V>) {
        self.extend(other.into_iter())
    }
    fn len(&self) -> usize {
        self.len()
    }
}

struct CMWrap<K: Ord + Clone, V: Clone, M: PtrAlloc<K, V, SIZE>, const SIZE: usize>(
    ChunkMap<K, V, M, SIZE>,
);

impl<K, V, M, const SIZE: usize> Collection<K, V> for CMWrap<K, V, M, SIZE>
where
    K: Hash + Ord + Clone + Rand,
    V: Hash + Ord + Clone + Rand,
    M: PtrAlloc<K, V, SIZE>,
{
    fn new() -> Self {
        CMWrap(ChunkMap::new())
    }
    fn insert_many(&mut self, chunk: Vec<(K, V)>) {
        self.0 = self.0.insert_many(chunk)
    }
    fn insert(&mut self, k: K, v: V) -> Option<V> {
        let (m, prev) = self.0.insert(k, v);
        self.0 = m;
        prev
    }
    fn remove<Q>(&mut self, k: &Q) -> Option<V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>,
    {
        let (m, prev) = self.0.remove(k);
        self.0 = m;
        prev
    }
    fn get<Q>(&self, k: &Q) -> Option<&V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>,
    {
        self.0.get(k)
    }
    fn merge_into(&mut self, other: CMWrap<K, V, M, SIZE>) {
        self.0 = self.0.union(&other.0, |_, _, v| Some(v.clone()))
    }
    fn len(&self) -> usize {
        self.0.len()
    }
}

struct COWrap<K: Ord + Clone, V: Clone, M: PtrAlloc<K, V, SIZE>, const SIZE: usize>(
    ChunkMap<K, V, M, SIZE>,
);

impl<K, V, M, const SIZE: usize> Collection<K, V> for COWrap<K, V, M, SIZE>
where
    K: Hash + Ord + Clone + Rand,
    V: Hash + Ord + Clone + Rand,
    M: PtrAlloc<K, V, SIZE>,
{
    fn new() -> Self {
        COWrap(ChunkMap::new())
    }
    fn insert_many(&mut self, chunk: Vec<(K, V)>) {
        for (k, v) in chunk {
            self.0.insert_cow(k, v);
        }
    }
    fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.0.insert_cow(k, v)
    }
    fn remove<Q>(&mut self, k: &Q) -> Option<V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>,
    {
        self.0.remove_cow(k)
    }
    fn get<Q>(&self, k: &Q) -> Option<&V>
    where
        Q: Ord + Hash + Clone,
        K: Borrow<Q>,
    {
        self.0.get(k)
    }
    fn merge_into(&mut self, other: COWrap<K, V, M, SIZE>) {
        self.0 = self.0.union(&other.0, |_, _, v| Some(v.clone()))
    }
    fn len(&self) -> usize {
        self.0.len()
    }
}

fn run_single<C, K, V>(size: usize)
where
    K: Hash + Ord + Clone + Rand + Send + Sync + 'static,
    V: Hash + Ord + Clone + Rand + Send + Sync + 'static,
    C: Collection<K, V>,
{
    let n = num_cpus::get();
    let keys = utils::randvec::<K>(n, size);
    let vals = utils::randvec::<V>(n, size);
    // warmup
    let mut wm = C::new();
    for ch in chunk(&keys, &vals, 100) {
        black_box(&mut wm).insert_many(black_box(ch));
    }
    for k in keys.iter().filter(|_| thread_rng().gen_bool(0.5)) {
        black_box(&mut wm).remove(black_box(k));
    }
    drop(wm);

    let chunks = chunk(&keys, &vals, 100);
    let begin = Instant::now();
    let mut m = C::new();
    for ch in chunks {
        black_box(&mut m).insert_many(black_box(ch));
    }
    let insertm = begin.elapsed();

    let op_len = min(keys.len() / 10, MAX_ADD);
    let begin = Instant::now();
    for i in 0..op_len {
        black_box(&mut m).remove(black_box(&keys[i])).unwrap();
    }
    let rm = begin.elapsed();

    let ins_chunk: Vec<_> = keys[0..op_len]
        .iter()
        .zip(vals[0..op_len].iter())
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let begin = Instant::now();
    for (k, v) in ins_chunk {
        black_box(&mut m).insert(black_box(k), black_box(v));
    }
    let insert = begin.elapsed();

    let begin = Instant::now();
    let mut i = 0;
    while i < MIN_ITER {
        for k in keys.iter() {
            i += 1;
            black_box(&m).get(black_box(k)).unwrap();
        }
    }
    let get = begin.elapsed();
    let iter = max(MIN_ITER, size);
    println!(
        "{},{:.0},{:.0},0,{:.0},0,{:.0}",
        size,
        utils::to_ns_per(insert, op_len),
        utils::to_ns_per(insertm, size),
        utils::to_ns_per(get, iter),
        utils::to_ns_per(rm, op_len),
    );
}

fn cow_suite_for<K, V, M, const SIZE: usize>(
    label: &str,
    keys: &[K],
    vals: &[V],
    alt_vals: &[V],
) where
    K: Ord + Clone,
    V: Clone,
    M: PtrAlloc<K, V, SIZE>,
{
    let size = keys.len();
    let op_len = min(size / 2, MAX_ADD);
    let snap_len = min(size / 10, 20_000);

    // Warm up allocator / thread-local pools
    {
        let mut w = ChunkMap::<K, V, M, SIZE>::new();
        for i in 0..min(size, 4_096) {
            w.insert_cow(keys[i].clone(), vals[i].clone());
        }
        drop(black_box(w));
    }

    // 1. Build via insert_cow (unique)
    let mut m = ChunkMap::<K, V, M, SIZE>::new();
    let begin = Instant::now();
    for (k, v) in keys.iter().cloned().zip(vals.iter().cloned()) {
        black_box(&mut m).insert_cow(black_box(k), black_box(v));
    }
    let build_cow = begin.elapsed();

    // 2. Unique remove_cow (still acyclic for MAY_CYCLE=true)
    let begin = Instant::now();
    for i in 0..op_len {
        black_box(&mut m).remove_cow(black_box(&keys[i])).unwrap();
    }
    let uniq_rm = begin.elapsed();

    // 3. Unique insert_cow (re-insert into full tree, still acyclic)
    let begin = Instant::now();
    for i in 0..op_len {
        black_box(&mut m)
            .insert_cow(black_box(keys[i].clone()), black_box(vals[i].clone()));
    }
    let uniq_ins = begin.elapsed();

    // 4. Shared-snapshot insert_cow (clone before each mutation -> forces make_mut copy)
    let begin = Instant::now();
    for i in 0..snap_len {
        let snap = m.clone();
        black_box(&mut m)
            .insert_cow(black_box(keys[i].clone()), black_box(alt_vals[i].clone()));
        black_box(snap);
    }
    let shared_ins = begin.elapsed();

    // 5. Drop entire acyclic map
    let mut m2 = m.clone();
    drop(m);
    let mut m_fresh = ChunkMap::<K, V, M, SIZE>::new();
    for (k, v) in keys.iter().cloned().zip(vals.iter().cloned()) {
        m_fresh.insert_cow(k, v);
    }
    let begin = Instant::now();
    drop(black_box(m_fresh));
    let drop_time = begin.elapsed();

    // 6. Unique get_mut_cow (in-place value update; conservatively clears ACYCLIC)
    let begin = Instant::now();
    for i in 0..op_len {
        let v = black_box(&mut m2).get_mut_cow(black_box(&keys[i])).unwrap();
        *v = alt_vals[i].clone();
    }
    let uniq_get_mut = begin.elapsed();

    // 7. Shared-snapshot get_mut_cow (clone before each mutation)
    let begin = Instant::now();
    for i in 0..snap_len {
        let snap = m2.clone();
        let v = black_box(&mut m2).get_mut_cow(black_box(&keys[i])).unwrap();
        *v = vals[i].clone();
        black_box(snap);
    }
    let shared_get_mut = begin.elapsed();

    drop(black_box(m2));

    println!(
        "{:<24} | {:7.1} | {:7.1} | {:7.1} | {:7.1} | {:7.1} | {:7.1} | {:7.2} ms",
        label,
        utils::to_ns_per(build_cow, size),
        utils::to_ns_per(uniq_ins, op_len),
        utils::to_ns_per(uniq_rm, op_len),
        utils::to_ns_per(uniq_get_mut, op_len),
        utils::to_ns_per(shared_ins, snap_len),
        utils::to_ns_per(shared_get_mut, snap_len),
        drop_time.as_secs_f64() * 1e3,
    );
}

fn run_cow_suite(size: usize) {
    let n = num_cpus::get();
    println!(
        "{:<24} | {:>7} | {:>7} | {:>7} | {:>7} | {:>7} | {:>7} | {:>10}",
        "mode (ns/op)", "build", "u_ins", "u_rm", "u_gmut", "s_ins", "s_gmut", "drop",
    );
    println!("{}", "-".repeat(97));

    // usize -> usize (SIZE = 512)
    let pk = utils::randvec::<usize>(n, size);
    let pv = utils::randvec::<usize>(n, size);
    let pa = utils::randvec::<usize>(n, size);
    cow_suite_for::<usize, usize, ArcMode, DEFAULT_SIZE>("arc ptr (512)", &pk, &pv, &pa);
    cow_suite_for::<usize, usize, RcMode, DEFAULT_SIZE>("rc  ptr (512)", &pk, &pv, &pa);
    cow_suite_for::<usize, usize, GcMode, DEFAULT_SIZE>("gc  ptr (512)", &pk, &pv, &pa);

    // usize -> usize (SIZE = 32)
    cow_suite_for::<usize, usize, ArcMode, 32>("arc ptr (32)", &pk, &pv, &pa);
    cow_suite_for::<usize, usize, RcMode, 32>("rc  ptr (32)", &pk, &pv, &pa);
    cow_suite_for::<usize, usize, GcMode, 32>("gc  ptr (32)", &pk, &pv, &pa);

    // DynUsize -> DynUsize (MAY_CYCLE = true, runtime-acyclic, SIZE = 512 & 32)
    let dk: Vec<DynUsize> = pk.iter().map(|&x| DynUsize::Int(x)).collect();
    let dv: Vec<DynUsize> = pv.iter().map(|&x| DynUsize::Int(x)).collect();
    let da: Vec<DynUsize> = pa.iter().map(|&x| DynUsize::Int(x)).collect();
    cow_suite_for::<DynUsize, DynUsize, ArcMode, DEFAULT_SIZE>(
        "arc dyn_ptr (512)",
        &dk,
        &dv,
        &da,
    );
    cow_suite_for::<DynUsize, DynUsize, GcMode, DEFAULT_SIZE>(
        "gc  dyn_ptr (512)",
        &dk,
        &dv,
        &da,
    );
    cow_suite_for::<DynUsize, DynUsize, ArcMode, 32>("arc dyn_ptr (32)", &dk, &dv, &da);
    cow_suite_for::<DynUsize, DynUsize, GcMode, 32>("gc  dyn_ptr (32)", &dk, &dv, &da);

    // DynVal -> DynVal (MAY_CYCLE = true, runtime-acyclic ArcStr enum, SIZE = 32, like Value)
    let sk = utils::randvec::<ArcStr>(n, size);
    let sv = utils::randvec::<ArcStr>(n, size);
    let sa = utils::randvec::<ArcStr>(n, size);
    let vk: Vec<DynVal> = sk.iter().cloned().map(DynVal::Str).collect();
    let vv: Vec<DynVal> = sv.iter().cloned().map(DynVal::Str).collect();
    let va: Vec<DynVal> = sa.iter().cloned().map(DynVal::Str).collect();
    cow_suite_for::<DynVal, DynVal, ArcMode, 32>("arc dyn_val (32)", &vk, &vv, &va);
    cow_suite_for::<DynVal, DynVal, RcMode, 32>("rc  dyn_val (32)", &vk, &vv, &va);
    cow_suite_for::<DynVal, DynVal, GcMode, 32>("gc  dyn_val (32)", &vk, &vv, &va);
}

fn usage() {
    println!("usage: <cm|cow|gcm|gcow|rcm|rcow|btm|hm> <ptr|str|val|dptr|dval> <size>");
    println!("       cowbench <size>");
}

type S = ArcStr;
type P = usize;
type V = Value;

fn main() {
    let args = Vec::from_iter(env::args());
    if args.len() == 3 && args[1] == "cowbench" {
        let size = args[2].parse::<usize>().unwrap();
        run_cow_suite(size);
        return;
    }
    if args.len() != 4 {
        usage()
    } else {
        let size = args[3].parse::<usize>().unwrap();
        match (args[1].as_ref(), args[2].as_ref()) {
            ("cm", "ptr") => {
                Bench::<CMWrap<P, P, ArcMode, DEFAULT_SIZE>, P, P>::run(size)
            }
            ("cm", "str") => {
                Bench::<CMWrap<S, S, ArcMode, DEFAULT_SIZE>, S, S>::run(size)
            }
            ("cm", "val") => Bench::<CMWrap<V, V, ArcMode, 32>, V, V>::run(size),
            ("cm", "dptr") => Bench::<
                CMWrap<DynUsize, DynUsize, ArcMode, DEFAULT_SIZE>,
                DynUsize,
                DynUsize,
            >::run(size),
            ("cm", "dval") => {
                Bench::<CMWrap<DynVal, DynVal, ArcMode, 32>, DynVal, DynVal>::run(size)
            }
            ("cmS", "ptr") => {
                Bench::<CMWrap<P, P, ArcMode, { DEFAULT_SIZE / 2 }>, P, P>::run(size)
            }
            ("cmS", "str") => {
                Bench::<CMWrap<S, S, ArcMode, { DEFAULT_SIZE / 2 }>, S, S>::run(size)
            }
            ("cmL", "ptr") => {
                Bench::<CMWrap<P, P, ArcMode, { DEFAULT_SIZE * 2 }>, P, P>::run(size)
            }
            ("cmL", "str") => {
                Bench::<CMWrap<S, S, ArcMode, { DEFAULT_SIZE * 2 }>, S, S>::run(size)
            }
            ("cow", "ptr") => {
                Bench::<COWrap<P, P, ArcMode, DEFAULT_SIZE>, P, P>::run(size)
            }
            ("cow", "str") => {
                Bench::<COWrap<S, S, ArcMode, DEFAULT_SIZE>, S, S>::run(size)
            }
            ("cow", "val") => Bench::<COWrap<V, V, ArcMode, 32>, V, V>::run(size),
            ("cow", "dptr") => Bench::<
                COWrap<DynUsize, DynUsize, ArcMode, DEFAULT_SIZE>,
                DynUsize,
                DynUsize,
            >::run(size),
            ("cow", "dval") => {
                Bench::<COWrap<DynVal, DynVal, ArcMode, 32>, DynVal, DynVal>::run(size)
            }
            ("cowS", "ptr") => {
                Bench::<COWrap<P, P, ArcMode, { DEFAULT_SIZE / 2 }>, P, P>::run(size)
            }
            ("cowS", "str") => {
                Bench::<COWrap<S, S, ArcMode, { DEFAULT_SIZE / 2 }>, S, S>::run(size)
            }
            ("cowL", "ptr") => {
                Bench::<COWrap<P, P, ArcMode, { DEFAULT_SIZE * 2 }>, P, P>::run(size)
            }
            ("cowL", "str") => {
                Bench::<COWrap<S, S, ArcMode, { DEFAULT_SIZE * 2 }>, S, S>::run(size)
            }
            ("gcm", "ptr") => {
                Bench::<CMWrap<P, P, GcMode, DEFAULT_SIZE>, P, P>::run(size)
            }
            ("gcm", "str") => {
                Bench::<CMWrap<S, S, GcMode, DEFAULT_SIZE>, S, S>::run(size)
            }
            ("gcm", "dptr") => Bench::<
                CMWrap<DynUsize, DynUsize, GcMode, DEFAULT_SIZE>,
                DynUsize,
                DynUsize,
            >::run(size),
            ("gcm", "dval") => {
                Bench::<CMWrap<DynVal, DynVal, GcMode, 32>, DynVal, DynVal>::run(size)
            }
            ("gcow", "ptr") => {
                Bench::<COWrap<P, P, GcMode, DEFAULT_SIZE>, P, P>::run(size)
            }
            ("gcow", "str") => {
                Bench::<COWrap<S, S, GcMode, DEFAULT_SIZE>, S, S>::run(size)
            }
            ("gcow", "dptr") => Bench::<
                COWrap<DynUsize, DynUsize, GcMode, DEFAULT_SIZE>,
                DynUsize,
                DynUsize,
            >::run(size),
            ("gcow", "dval") => {
                Bench::<COWrap<DynVal, DynVal, GcMode, 32>, DynVal, DynVal>::run(size)
            }
            ("rcm", "ptr") => {
                run_single::<CMWrap<P, P, RcMode, DEFAULT_SIZE>, P, P>(size)
            }
            ("rcm", "str") => {
                run_single::<CMWrap<S, S, RcMode, DEFAULT_SIZE>, S, S>(size)
            }
            ("rcm", "dval") => {
                run_single::<CMWrap<DynVal, DynVal, RcMode, 32>, DynVal, DynVal>(size)
            }
            ("rcow", "ptr") => {
                run_single::<COWrap<P, P, RcMode, DEFAULT_SIZE>, P, P>(size)
            }
            ("rcow", "str") => {
                run_single::<COWrap<S, S, RcMode, DEFAULT_SIZE>, S, S>(size)
            }
            ("rcow", "dval") => {
                run_single::<COWrap<DynVal, DynVal, RcMode, 32>, DynVal, DynVal>(size)
            }
            ("btm", "ptr") => Bench::<BTreeMap<P, P>, P, P>::run(size),
            ("btm", "str") => Bench::<BTreeMap<S, S>, S, S>::run(size),
            ("hm", "ptr") => Bench::<HashMap<P, P>, P, P>::run(size),
            ("hm", "str") => Bench::<HashMap<S, S>, S, S>::run(size),
            _ => usage(),
        }
    }
}
