use crate::{avl, chunk::DEFAULT_SIZE, map::MapM, ptr::ArcMode, set::SetM};
use alloc::{collections::BTreeMap, string::String, sync::Arc, vec, vec::Vec};
use arcstr::ArcStr;
use compact_str::CompactString;
use core::{
    borrow::Borrow,
    cmp::Ordering,
    fmt::Debug,
    hash::Hash,
    iter::{FromIterator, IntoIterator},
    ops::Bound::{Excluded, Included},
};

use hashbrown::{HashMap, HashSet};
use netidx_value::{ValArray, Value};
use rand::{thread_rng, Rng};

const STRSIZE_MAX: usize = 80;
const SIZE: usize = 500000;
const CHECK: usize = 5000;

macro_rules! make_tests {
    ($name:ident) => {
        paste::item! {
            #[test]
            fn [<$name _i32_i32>]() {
                $name::<i32, i32>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _i32_usize>]() {
                $name::<i32, usize>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _usize_i32>]() {
                $name::<usize, i32>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _usize_usize>]() {
                $name::<usize, usize>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _i32_string>]() {
                $name::<i32, Arc<str>>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _string_i32>]() {
                $name::<Arc<str>, i32>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _usize_string_pair>]() {
                $name::<usize, (Arc<str>, Arc<str>)>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _string_pair_usize>]() {
                $name::<(Arc<str>, Arc<str>), usize>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _i32_map_usize_usize>]() {
                $name::<i32, crate::map::Map<usize, usize, 32>>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _cstring_usize>]() {
                $name::<CompactString, usize>();
            }
        }

        paste::item! {
            #[test]
            fn [<$name _value_usize>]() {
                $name::<Value, usize>();
            }
        }
    };
}

trait Rand: Sized {
    fn rand<R: Rng>(r: &mut R) -> Self;
}

impl Rand for crate::map::Map<usize, usize, 32> {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let mut m = crate::map::Map::new();
        for _ in 0..64 {
            let k = r.gen();
            let v = r.gen();
            m.insert_cow(k, v);
        }
        m
    }
}

impl Rand for Value {
    fn rand<R: Rng>(r: &mut R) -> Self {
        match r.gen_range(0..5) {
            0 => Value::I64(r.gen()),
            1 => Value::F64(r.gen()),
            2 => {
                let a = ValArray::from_iter_exact(
                    (0..r.gen_range(0..5)).into_iter().map(|_| Value::rand(r)),
                );
                Value::Array(a)
            }
            3 => Value::String(ArcStr::rand(r)),
            4 => Value::Null,
            _ => unreachable!(),
        }
    }
}

impl Rand for CompactString {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let mut s = String::new();
        for _ in 0..r.gen_range(0..STRSIZE_MAX) {
            s.push(r.gen())
        }
        CompactString::from(s.as_str())
    }
}

impl Rand for ArcStr {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let mut s = String::new();
        for _ in 0..r.gen_range(0..STRSIZE_MAX) {
            s.push(r.gen())
        }
        ArcStr::from(s.as_str())
    }
}

impl<T: Rand, U: Rand> Rand for (T, U) {
    fn rand<R: Rng>(r: &mut R) -> Self {
        (T::rand(r), U::rand(r))
    }
}

impl Rand for Arc<str> {
    fn rand<R: Rng>(r: &mut R) -> Self {
        let mut s = String::new();
        for _ in 0..r.gen_range(0..STRSIZE_MAX) {
            s.push(r.gen())
        }
        Arc::from(s.as_str())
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

fn random<T: Rand>() -> T {
    let mut rng = rand::thread_rng();
    T::rand(&mut rng)
}

fn randvec<T: Rand>(len: usize) -> Vec<T> {
    (0..len).map(|_| random()).collect()
}

fn permutation<T: Clone>(v: &Vec<T>) -> Vec<T> {
    use rand::{seq::SliceRandom, thread_rng};
    let mut v = v.clone();
    v.shuffle(&mut thread_rng());
    v
}

fn insert<I, K, V>(r: I) -> avl::Tree<K, V, ArcMode, DEFAULT_SIZE>
where
    I: IntoIterator<Item = (K, V)>,
    K: Ord + Clone + Debug,
    V: Clone + Debug,
{
    let mut t = avl::Tree::new();
    for (k, v) in r {
        t = t.insert(k.clone(), v.clone()).0;
        if t.len() % CHECK == 0 {
            t.invariant();
        }
    }
    t.invariant();
    t
}

#[test]
fn test_insert_int_seq_asc() {
    let t = insert((0..SIZE).into_iter().map(|i| (i, i)));
    let len = t.len();
    if len != SIZE {
        panic!("length is wrong expected 10000 got {}", len)
    }
}

#[test]
fn test_insert_int_seq_dec() {
    let t = insert(((0..SIZE).into_iter().map(|i| (i, i))).rev());
    let len = t.len();
    if len != SIZE {
        panic!("length is wrong expected 10000 got {}", len)
    }
}

#[test]
fn test_insert_int_rand() {
    insert(randvec::<i32>(SIZE).iter().map(|i| (*i, *i)));
    ()
}

fn test_get_rand_gen<K, V>()
where
    K: Ord + Clone + Debug + Hash + Rand,
    V: Ord + Clone + Debug + Hash + Rand,
{
    let mut vals = randvec::<(K, V)>(SIZE);
    dedup_with(&mut vals, |(ref k, _)| k);
    let t = insert(vals.iter().cloned());
    for (k, v) in &vals {
        assert_eq!(t.get(k).unwrap(), v);
    }
}

make_tests!(test_get_rand_gen);

fn test_insert_remove_rand_gen<K, V>()
where
    K: Ord + Clone + Debug + Rand + Hash,
    V: Ord + Clone + Debug + Rand + Hash,
{
    let mut v = randvec::<(K, V)>(SIZE);
    dedup_with(&mut v, |(ref k, _)| k);
    let mut t = avl::Tree::<_, _, ArcMode, DEFAULT_SIZE>::new();
    for (k, v) in &v {
        let (tn, p) = t.insert(k.clone(), v.clone());
        assert_eq!(p, None);
        t = tn;
        assert_eq!(t.get(k).unwrap(), v);
        if t.len() % CHECK == 0 {
            let (tn, p) = t.remove(k);
            assert_eq!(p.as_ref(), Some(v));
            t = tn;
            assert_eq!(t.get(k), Option::None);
        }
    }
    t.invariant();
}

make_tests!(test_insert_remove_rand_gen);

fn test_cow_rand_gen<K, V>()
where
    K: Ord + Clone + Debug + Rand + Hash,
    V: Ord + Clone + Debug + Rand + Hash,
{
    let mut model: HashMap<K, V> = HashMap::new();
    let mut v = randvec::<(K, V)>(SIZE);
    let mut o = randvec::<(K, V)>(SIZE);
    dedup_with(&mut v, |(ref k, _)| k);
    dedup_with(&mut o, |(ref k, _)| k);
    let v = v;
    let o = o;
    let t = insert(v.iter().cloned());
    for (k, v) in &v {
        model.insert(k.clone(), v.clone());
    }
    let mut cow = t.clone();
    for (i, (k, v)) in o.iter().enumerate() {
        *cow.get_or_insert_cow(k.clone(), || v.clone()) = v.clone();
        model.insert(k.clone(), v.clone());
        assert_eq!(cow.get(k), Some(v));
        if i > 0 && i % CHECK == 0 {
            loop {
                let j = rand::thread_rng().gen_range(0..i);
                let k = &o[j].0;
                if let Some(v) = model.remove(k) {
                    let p = cow.remove_cow(k);
                    assert_eq!(p.as_ref(), Some(&v));
                    assert_eq!(cow.get(k), Option::None);
                    break;
                }
            }
        }
        if i > 0 && i % CHECK == 1 {
            loop {
                let j = rand::thread_rng().gen_range(0..i);
                let k = &o[j].0;
                if let Some(mv) = model.get_mut(k) {
                    let v: V = random();
                    *cow.get_mut_cow(k).unwrap() = v.clone();
                    *mv = v.clone();
                    assert_eq!(cow.get(k), model.get(k));
                    break;
                }
            }
        }
    }
    cow.invariant();
    t.invariant();
    // check that the original is unchanged after the cow was modified
    assert_eq!(t.len(), v.len());
    for (k, v) in &v {
        assert_eq!(t.get(k), Some(v))
    }
    // check that the cow matches the model
    assert_eq!(model.len(), cow.len());
    for (k, v) in &model {
        assert_eq!(cow.get(k), Some(v))
    }
    for (k, v) in &cow {
        assert_eq!(model.get(k), Some(v))
    }
}

make_tests!(test_cow_rand_gen);

#[test]
fn test_insert_many_small() {
    let v: Vec<i32> = vec![
        1, 9, 16, 11, 7, 12, 8, 12, 12, 11, 9, 12, 9, 7, 16, 9, 1, 9, 1, 1, 22, 112,
    ];
    let mut t = avl::Tree::<_, _, ArcMode, DEFAULT_SIZE>::new()
        .insert_many(v.iter().map(|k| (*k, *k)));
    t.invariant();
    for k in &v {
        assert_eq!(t.get(k).unwrap(), k)
    }
    t = t.remove(&22i32).0;
    t = t.remove(&112i32).0;
    t.invariant();
    for k in &v {
        if *k == 22i32 || *k == 112i32 {
            assert_eq!(t.get(k), Option::None);
        } else {
            assert_eq!(t.get(k), Option::Some(k));
        }
    }
    let v2: Vec<i32> = vec![12i32, 987i32, 19i32, 98i32];
    t = t.insert_many(v2.iter().map(|k| (k.clone(), k.clone())));
    for k in &v2 {
        assert_eq!(t.get(k).unwrap(), k);
    }
}

fn dedup_with<K, T, F>(v: &mut Vec<T>, f: F)
where
    F: Fn(&T) -> &K,
    K: Ord + Clone + Hash,
{
    let mut seen = HashSet::new();
    let mut i = 0;
    while i < v.len() {
        if seen.contains(f(&v[i])) {
            v.remove(i);
        } else {
            seen.insert(f(&v[i]).clone());
            i += 1
        }
    }
}

fn test_insert_many_gen<K, V>()
where
    K: Ord + Clone + Debug + Rand + Hash,
    V: Ord + Clone + Debug + Rand + Hash,
{
    let mut v = randvec::<(K, V)>(SIZE);
    dedup_with(&mut v, |(ref k, _)| k);
    let mut t = avl::Tree::<_, _, ArcMode, DEFAULT_SIZE>::new()
        .insert_many(v.iter().map(|(k, v)| (k.clone(), v.clone())));
    t.invariant();
    for (k, v) in &v {
        assert_eq!(t.get(k).unwrap(), v)
    }
    {
        let mut i = 0;
        for (k, _) in &v {
            if i % CHECK == 0 {
                t = t.remove(k).0;
                t.invariant();
            }
            i = i + 1;
        }
        i = 0;
        for (k, v) in &v {
            if i % CHECK == 0 {
                assert_eq!(t.get(k), None);
            } else {
                assert_eq!(t.get(k), Some(v));
            }
            i = i + 1;
        }
    };
    let v2 = {
        let len = v.len();
        v.append(&mut randvec::<(K, V)>(SIZE));
        dedup_with(&mut v, |(ref k, _)| k);
        v.split_off(len)
    };
    t = t.insert_many(v2.iter().map(|(k, v)| (k.clone(), v.clone())));
    t.invariant();
    {
        let mut i = 0;
        for (k, v) in &v {
            if i % CHECK != 0 {
                assert_eq!(t.get(k), Some(v));
            }
            i += 1
        }
    }
    for (k, v) in &v2 {
        assert_eq!(t.get(k), Some(v));
    }
    let mut i = 0;
    t = t.update_many(
        v2.iter().map(|(k, v)| (k.clone(), v.clone())),
        &mut |k, v, cur| {
            i += 1;
            assert_eq!(cur, Some((&k, &v)));
            None
        },
    );
    t.invariant();
    assert_eq!(i, v2.len());
    for (k, _) in &v2 {
        assert_eq!(t.get(k), None)
    }
}

make_tests!(test_insert_many_gen);

fn test_map_rand_gen<K, V>()
where
    K: Ord + Clone + Debug + Rand + Hash,
    V: Ord + Clone + Debug + Rand + Hash,
{
    let mut vals = randvec::<(K, V)>(SIZE);
    dedup_with(&mut vals, |(ref k, _)| k);
    let mut t = MapM::new();
    let mut i = 0;
    for (k, v) in &vals {
        t = t.insert(k.clone(), v.clone()).0;
        assert_eq!(t.get(k).unwrap(), v);
        i = i + 1;
    }
    for (k, v) in &vals {
        assert_eq!(t.get(k).unwrap(), v);
    }
    t.invariant();

    i = 0;
    for (k, _) in &vals {
        t = t.remove(k).0;
        i = i + 1;
    }
    for (k, _) in &vals {
        assert_eq!(t.get(k), Option::None);
    }
    t.invariant();
}

make_tests!(test_map_rand_gen);

fn test_map_iter_gen<K, V>()
where
    K: Ord + Clone + Debug + Rand + Hash,
    V: Ord + Clone + Debug + Rand + Hash,
{
    let mut vals = randvec::<(K, V)>(SIZE);
    dedup_with(&mut vals, |(ref k, _)| k);
    let t = MapM::new().insert_many(vals.iter().cloned());
    t.invariant();
    assert_eq!(vals.len(), t.len());
    vals.sort_unstable_by(|t0, t1| t0.0.cmp(&t1.0));
    let mut i = 0;
    for (k, v) in &t {
        let (k_, v_) = (&vals[i].0, &vals[i].1);
        assert_eq!(k, k_);
        assert_eq!(v, v_);
        i = i + 1;
    }
    assert_eq!(i, vals.len())
}

make_tests!(test_map_iter_gen);

fn test_map_iter_mut_gen<K, V>()
where
    K: Ord + Clone + Debug + Rand + Hash,
    V: Ord + Clone + Debug + Rand + Hash,
{
    let mut vals = randvec::<(K, V)>(SIZE);
    dedup_with(&mut vals, |(ref k, _)| k);
    let mut model: BTreeMap<K, V> = BTreeMap::from_iter(vals.iter().cloned());
    let model_u: BTreeMap<K, V> = BTreeMap::from_iter(vals.iter().cloned());
    let mut t = MapM::new().insert_many(vals.iter().cloned());
    let u = t.clone();
    t.invariant();
    u.invariant();
    // t and model are equal
    assert_eq!(model.len(), t.len());
    for ((k, v), (k_, v_)) in t.into_iter().zip(model.iter()) {
        assert_eq!(k, k_);
        assert_eq!(v, v_);
    }
    // mutate t and model
    assert_eq!(model.len(), t.len());
    let mut iter = t.iter_mut_cow();
    let mut miter = model.iter_mut();
    let mut i = 0;
    while i < vals.len() {
        let ((k, v), (k_, v_)) = if rand::thread_rng().gen_bool(0.8) {
            let p = iter.next().unwrap();
            let p_ = miter.next().unwrap();
            (p, p_)
        } else {
            let p = iter.next_back().unwrap();
            let p_ = miter.next_back().unwrap();
            (p, p_)
        };
        assert_eq!(k, k_);
        assert_eq!(v, v_);
        let n: V = random();
        *v = n.clone();
        *v_ = n;
        i += 1;
    }
    assert_eq!(iter.next(), None);
    assert_eq!(iter.next_back(), None);
    t.invariant();
    // t and model are equal after mutation
    assert_eq!(model.len(), t.len());
    for ((k, v), (k_, v_)) in t.into_iter().zip(model.iter()) {
        assert_eq!(k, k_);
        assert_eq!(v, v_);
    }
    // u is unchanged after t's mutation because COW
    u.invariant();
    assert_eq!(model_u.len(), u.len());
    for ((k, v), (k_, v_)) in u.into_iter().zip(model_u.iter()) {
        assert_eq!(k, k_);
        assert_eq!(v, v_);
    }
}

make_tests!(test_map_iter_mut_gen);

#[test]
fn test_map_range_small() {
    let mut v = Vec::new();
    v.extend((-5000..5000).into_iter());
    let t = MapM::new().insert_many(v.iter().map(|x| (*x, *x)));
    t.invariant();
    assert_eq!(t.len(), 10000);
    {
        let mut i = 0;
        for e in &t {
            assert_eq!(e.0, e.1);
            assert_eq!(&v[i], e.0);
            assert!(i < 10000);
            i += 1
        }
        assert_eq!(i, 10000)
    }
    {
        let mut i = 5000;
        for e in t.range(0..100) {
            assert_eq!(e.0, e.1);
            assert_eq!(&v[i], e.0);
            assert!(i < 5100);
            i += 1
        }
        assert_eq!(i, 5100)
    }
    {
        let mut i = 5000;
        for e in t.range((Excluded(&0), Included(&100))) {
            assert_eq!(e.0, e.1);
            assert_eq!(&v[i + 1], e.0);
            assert!(i < 5100);
            i += 1
        }
        assert_eq!(i, 5100)
    }
    {
        let mut i = 7300;
        for e in t.range(2300..3500) {
            assert_eq!(e.0, e.1);
            assert_eq!(&v[i], e.0);
            assert!(i < 8500);
            i += 1
        }
        assert_eq!(i, 8500)
    }
    {
        let mut i = 7900;
        for e in t.range(2900..) {
            assert_eq!(e.0, e.1);
            assert_eq!(&v[i], e.0);
            assert!(i < 10000);
            i += 1
        }
        assert_eq!(i, 10000)
    }
    {
        let mut i = 0;
        for e in t.range(-5000..-4000) {
            assert_eq!(e.0, e.1);
            assert_eq!(&v[i], e.0);
            assert!(i < 1000);
            i += 1
        }
        assert_eq!(i, 1000)
    }
    {
        let mut i = 0;
        for _ in t.range((Excluded(&-5000), Excluded(&-4999))) {
            i += 1
        }
        assert_eq!(i, 0)
    }
    {
        let mut i = 0;
        for _ in t.range(1..=0) {
            i += 1
        }
        assert_eq!(i, 0)
    }
}

fn test_map_range_gen<K, V>()
where
    K: Ord + Clone + Debug + Rand + Hash,
    V: Ord + Clone + Debug + Rand + Hash,
{
    let mut vals = randvec::<(K, V)>(SIZE);
    dedup_with(&mut vals, |(ref k, _)| k);
    let dd_len = vals.len();
    let mut t: MapM<K, V> = MapM::new();
    t = t.insert_many(vals.iter().map(|(k, v)| (k.clone(), v.clone())));
    t.invariant();
    vals.sort_unstable_by(|t0, t1| t0.0.cmp(&t1.0));
    let (start, end) = loop {
        let mut r = rand::thread_rng();
        let i = r.gen_range(0..dd_len);
        let j = r.gen_range(0..dd_len);
        if i == j {
            continue;
        } else if i < j {
            break (i, j);
        } else {
            break (j, i);
        }
    };
    {
        let mut i = start;
        for (k, v) in t.range(&vals[i].0..&vals[end].0) {
            let (k_, v_) = (&vals[i].0, &vals[i].1);
            assert_eq!(k, k_);
            assert_eq!(v, v_);
            assert!(i < end);
            i += 1;
        }
        assert_eq!(i, end);
    }
    {
        let mut i = start;
        let lbound = Excluded(&vals[i].0);
        let ubound = Included(&vals[end].0);
        for (k, v) in t.range((lbound, ubound)) {
            let (k_, v_) = (&vals[i + 1].0, &vals[i + 1].1);
            assert_eq!(k, k_);
            assert_eq!(v, v_);
            assert!(i < end);
            i += 1;
        }
        assert_eq!(i, end);
    }
    {
        let mut i = 0;
        for (k, v) in t.range(..&vals[end].0) {
            let (k_, v_) = (&vals[i].0, &vals[i].1);
            assert_eq!(k, k_);
            assert_eq!(v, v_);
            assert!(i < end);
            i += 1;
        }
        assert_eq!(i, end);
    }
    {
        let mut i = end;
        let mut r = t.range(&vals[start].0..&vals[end].0);
        while let Some((k, v)) = r.next_back() {
            assert!(i > start);
            i -= 1;
            let (k_, v_) = (&vals[i].0, &vals[i].1);
            assert_eq!(k, k_);
            assert_eq!(v, v_);
        }
        assert_eq!(i, start);
    }
}

make_tests!(test_map_range_gen);

fn test_set_gen<T: Borrow<T> + Ord + Clone + Debug + Rand + Hash>() {
    let mut v = randvec::<T>(SIZE);
    dedup_with(&mut v, |k| k);
    let mut t = SetM::new();
    let mut i = 0;
    for k in &v {
        let (tn, p) = t.insert(k.clone());
        t = tn;
        assert_eq!(p, false);
        assert_eq!(t.contains(k), true);
        if i % (CHECK * 10) == 0 {
            for j in 0..i {
                assert_eq!(t.contains(&v[j]), true)
            }
            t.invariant()
        }
        i += 1
    }
    i = 0;
    for k in &v {
        let (tn, p) = t.remove(k);
        t = tn;
        assert_eq!(p, true);
        if i % (CHECK * 10) == 0 {
            for j in 0..i {
                assert_eq!(t.contains(&v[j]), false);
            }
            for j in (i + 1)..v.len() {
                assert_eq!(t.get(&v[j]), Some(&v[j]));
            }
            t.invariant()
        }
        i += 1
    }
}

#[test]
fn test_set() {
    test_set_gen::<i32>();
    test_set_gen::<usize>();
    test_set_gen::<Arc<str>>();
    test_set_gen::<(i32, Arc<str>)>();
}

#[test]
fn test_ord0() {
    let mut v0 = randvec::<i32>(SIZE);
    let mut v1 = randvec::<i32>(SIZE);
    let s0 = v0.iter().map(|v| v.clone()).collect::<SetM<_>>();
    let s1 = v1.iter().map(|v| v.clone()).collect::<SetM<_>>();
    let s2: SetM<_> = permutation(&v0).iter().map(|v| *v).collect();
    let s3: SetM<_> = permutation(&v0).iter().map(|v| *v).collect();
    v0.sort();
    v0.dedup();
    v1.sort();
    v1.dedup();
    assert_eq!(v0.cmp(&v1), s0.cmp(&s1));
    assert_eq!(s2.cmp(&s3), Ordering::Equal)
}

#[test]
fn test_ord1() {
    let mut v0 = randvec::<i32>(SIZE);
    let v1 = permutation(&v0);
    let mut v2 = permutation(&v0);
    let mut v3 = permutation(&v0);
    v2[thread_rng().gen_range(0..SIZE)] += 1;
    v3[thread_rng().gen_range(0..SIZE)] -= 1;
    let s0 = v0.iter().map(|v| v.clone()).collect::<SetM<_>>();
    let s1 = v1.iter().map(|v| v.clone()).collect::<SetM<_>>();
    let s2 = v2.iter().map(|v| v.clone()).collect::<SetM<_>>();
    let s3 = v3.iter().map(|v| v.clone()).collect::<SetM<_>>();
    v0.sort();
    v0.dedup();
    v2.sort();
    v2.dedup();
    v3.sort();
    v3.dedup();
    assert!(s0 == s1);
    assert_eq!(s0.cmp(&s1), Ordering::Equal);
    assert_eq!(s0.cmp(&s2), v0.cmp(&v2));
    assert_eq!(s0.cmp(&s3), v0.cmp(&v3));
}

fn test_union_gen<T: Borrow<T> + Ord + Clone + Debug + Rand + Hash>() {
    let mut v0 = randvec::<T>(SIZE);
    let mut v1 = randvec::<T>(SIZE);
    dedup_with(&mut v0, |k| k);
    dedup_with(&mut v1, |k| k);
    let m0 = MapM::from_iter(v0.iter().map(|k| (k.clone(), 1)));
    let m1 = MapM::from_iter(v1.iter().map(|k| (k.clone(), 1)));
    let m2 = m0.union(&m1, |_, v0, v1| Some(v0 + v1));
    m2.invariant();
    let mut hm = HashMap::new();
    for k in v0.iter().chain(v1.iter()) {
        *hm.entry(k.clone()).or_insert(0) += 1;
    }
    for (k, v) in &hm {
        assert!(m2.get(k).unwrap() == v)
    }
    for (k, v) in &m2 {
        assert!(hm.get(k).unwrap() == v)
    }
}

#[test]
fn test_union() {
    test_union_gen::<i32>();
    test_union_gen::<usize>();
    test_union_gen::<Arc<str>>();
    test_union_gen::<(i32, Arc<str>)>();
}

fn test_intersect_gen<T: Borrow<T> + Ord + Clone + Debug + Rand + Hash>() {
    let mut v0 = randvec::<T>(SIZE);
    let mut v1 = randvec::<T>(SIZE);
    dedup_with(&mut v0, |k| k);
    dedup_with(&mut v1, |k| k);
    let m0 = MapM::from_iter(v0.iter().map(|k| (k.clone(), 1)));
    let m1 = MapM::from_iter(v1.iter().map(|k| (k.clone(), 1)));
    let m2 = m0.intersect(&m1, |_, v0, v1| Some(v0 + v1));
    m2.invariant();
    let mut hm0 = HashMap::new();
    let mut hm1 = HashMap::new();
    let mut hm2 = HashMap::new();
    let ins = |v: Vec<T>, hm: &mut HashMap<T, i32>| {
        for k in v.iter() {
            *hm.entry(k.clone()).or_insert(0) += 1;
        }
    };
    ins(v0, &mut hm0);
    ins(v1, &mut hm1);
    for (k, v0) in &hm0 {
        match hm1.get(k) {
            None => (),
            Some(v1) => {
                hm2.insert(k.clone(), *v0 + *v1);
            }
        }
    }
    for (k, v) in &hm2 {
        assert_eq!(v, m2.get(k).unwrap())
    }
    for (k, v) in &m2 {
        assert_eq!(v, hm2.get(k).unwrap())
    }
}

#[test]
fn test_intersect() {
    test_intersect_gen::<i32>();
    test_intersect_gen::<usize>();
    test_intersect_gen::<Arc<str>>();
    test_intersect_gen::<(i32, Arc<str>)>();
}

fn test_diff_gen<T: Borrow<T> + Ord + Clone + Debug + Rand + Hash>() {
    let mut v0 = randvec::<T>(SIZE);
    let mut v1 = randvec::<T>(SIZE);
    dedup_with(&mut v0, |k| k);
    dedup_with(&mut v1, |k| k);
    let m0 = MapM::from_iter(v0.iter().map(|k| (k.clone(), ())));
    let m1 = MapM::from_iter(v1.iter().map(|k| (k.clone(), ())));
    let m2 = m0.diff(&m1, |_, (), ()| None);
    m2.invariant();
    let mut hm = HashMap::new();
    for k in v0.iter() {
        hm.insert(k, ());
    }
    for k in &v1 {
        hm.remove(k);
    }
    for (k, ()) in &hm {
        m2.get(k).unwrap();
    }
    for (k, ()) in &m2 {
        hm.get(k).unwrap();
    }
}

#[test]
fn test_diff() {
    test_diff_gen::<i32>();
    test_diff_gen::<usize>();
    test_diff_gen::<Arc<str>>();
    test_diff_gen::<(i32, Arc<str>)>();
}

#[cfg(feature = "serde")]
#[test]
fn test_serde_map() {
    let k = randvec::<i32>(SIZE);
    let v = randvec::<i32>(SIZE);
    let m0 = MapM::from_iter(k.iter().zip(v.iter()).map(|(k, v)| (*k, *v)));
    let json = serde_json::to_string(&m0).unwrap();
    let m1: MapM<i32, i32> = serde_json::from_str(&json).unwrap();
    assert_eq!(&m0, &m1)
}

#[cfg(feature = "serde")]
#[test]
fn test_serde_set() {
    let v = randvec::<i32>(SIZE);
    let s0 = SetM::from_iter(v.iter().map(|v| *v));
    let json = serde_json::to_string(&s0).unwrap();
    let s1: SetM<i32> = serde_json::from_str(&json).unwrap();
    assert_eq!(&s0, &s1)
}

#[cfg(feature = "rayon")]
#[test]
fn test_rayon_map() {
    use rayon::prelude::*;
    let k = randvec::<i32>(SIZE);
    let v = randvec::<i32>(SIZE);
    let m0 = MapM::from_iter(k.iter().zip(v.iter()).map(|(k, v)| (*k, *v)));
    let sum_par: i64 = m0.into_par_iter().map(|(_, v)| *v as i64).sum();
    let sum_seq: i64 = m0.into_iter().map(|(_, v)| *v as i64).sum();
    assert_eq!(sum_par, sum_seq);
    let m1 = m0
        .into_par_iter()
        .map(|(k, v)| (*k, *v))
        .collect::<MapM<_, _>>();
    assert_eq!(m0, m1)
}

#[cfg(feature = "rayon")]
#[test]
fn test_rayon_set() {
    use rayon::prelude::*;
    let v = randvec::<i32>(SIZE);
    let s0 = SetM::from_iter(v.iter().copied());
    let sum_par: i64 = s0.into_par_iter().map(|v| *v as i64).sum();
    let sum_seq: i64 = s0.into_iter().map(|v| *v as i64).sum();
    assert_eq!(sum_par, sum_seq);
    let s1 = s0.into_par_iter().map(|v| *v).collect::<SetM<_>>();
    assert_eq!(s0, s1)
}

fn remove_random_contig_slice(
    v: &Vec<(i32, i32)>,
    map: &MapM<i32, i32>,
) -> (HashMap<i32, i32>, MapM<i32, i32>) {
    let start = rand::thread_rng().gen_range(0..v.len() - 1);
    let end = rand::thread_rng().gen_range(start..v.len());
    let r = v
        .iter()
        .enumerate()
        .filter_map(|(i, kv)| {
            if i >= start && i < end {
                Some(kv)
            } else {
                None
            }
        })
        .copied()
        .collect::<HashMap<_, _>>();
    let map_r = map.update_many(r.iter().map(|(k, _)| (*k, ())), |_, _, _| None);
    map_r.invariant();
    (r, map_r)
}

fn remove_random_entries(
    v: &Vec<(i32, i32)>,
    map: &MapM<i32, i32>,
) -> (HashMap<i32, i32>, MapM<i32, i32>) {
    let mut rng = rand::thread_rng();
    let r = v
        .iter()
        .filter(|(_, _)| rng.gen_range(0..4) == 0)
        .copied()
        .collect::<HashMap<_, _>>();
    let map_r = map.update_many(r.iter().map(|(k, _)| (*k, ())), |_, _, _| None);
    map_r.invariant();
    (r, map_r)
}

fn remove_maybe_nonexist_entries(
    map: &MapM<i32, i32>,
) -> (HashMap<i32, i32>, MapM<i32, i32>) {
    let size = rand::thread_rng().gen_range(10..SIZE);
    let r = randvec::<(i32, i32)>(size)
        .into_iter()
        .collect::<HashMap<_, _>>();
    let map_r = map.update_many(r.iter().map(|(k, _)| (*k, ())), |_, _, _| None);
    map_r.invariant();
    (r, map_r)
}

fn check_removed(v: &Vec<(i32, i32)>, r: &HashMap<i32, i32>, map_r: &MapM<i32, i32>) {
    let expected_len =
        v.iter().fold(
            v.len(),
            |len, (k, _)| {
                if r.contains_key(k) {
                    len - 1
                } else {
                    len
                }
            },
        );
    assert_eq!(map_r.len(), expected_len);
    for (k, v) in v {
        if r.contains_key(k) {
            assert_eq!(None, map_r.get(k));
        } else {
            assert_eq!(Some(v), map_r.get(k));
        }
    }
}

#[test]
fn test_remove_many_patterns() {
    let size = rand::thread_rng().gen_range(10..SIZE);
    let mut v = randvec::<(i32, i32)>(size);
    dedup_with(&mut v, |(k, _)| k);
    v.sort_by_key(|(k, _)| *k);
    let map = MapM::from_iter(v.iter().copied());
    map.invariant();
    for (k, v) in &v {
        assert_eq!(Some(v), map.get(k));
    }
    let (r, map_r) = remove_random_contig_slice(&v, &map);
    check_removed(&v, &r, &map_r);
    let (r, map_r) = remove_random_entries(&v, &map);
    check_removed(&v, &r, &map_r);
    let (r, map_r) = remove_maybe_nonexist_entries(&map);
    check_removed(&v, &r, &map_r);
}

// Arbitrary VALUE nesting (a map whose values contain maps, N deep)
// must be droppable without overflowing the thread stack: node
// destruction re-enters `Node::drop` once per nesting level, and the
// re-entrancy guard (avl.rs `MAX_DROP_DEPTH`) defers past-threshold
// nodes to a thread-local queue drained iteratively by the outermost
// frame. 500k levels on a 256KiB stack — without the guard this
// overflows in well under 10k levels. Pool-only: the guard needs
// thread-locals (std), which the pool configuration implies.
#[cfg(feature = "pool")]
#[test]
fn test_deeply_nested_map_drop() {
    // constructed and dropped, never read — the fields exist for
    // their drop behavior
    #[allow(dead_code)]
    #[derive(Clone)]
    enum Nest {
        Leaf,
        M(crate::map::Map<usize, Nest, 8>),
    }
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            let mut v = Nest::Leaf;
            for _ in 0..500_000 {
                let m = crate::map::Map::<usize, Nest, 8>::new();
                let (m, _) = m.insert(0, v);
                v = Nest::M(m);
            }
            // A shared clone's drop is shallow regardless.
            let shared = v.clone();
            drop(shared);
            // The LAST reference: the full re-entrant destruction.
            drop(v);
        })
        .expect("spawn")
        .join()
        .expect("deep nested map drop overflowed the stack");
}

#[cfg(feature = "pool")]
#[test]
fn test_deeply_nested_map_drop_at_thread_teardown() {
    use std::cell::RefCell;
    // constructed and dropped, never read — the fields exist for
    // their drop behavior
    #[allow(dead_code)]
    #[derive(Clone)]
    enum Nest {
        Leaf,
        M(crate::map::Map<usize, Nest, 8>),
    }
    std::thread_local! {
        static SLOT: RefCell<Option<Nest>> = RefCell::new(None);
    }
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            SLOT.with(|s| assert!(s.borrow().is_none()));
            let mut v = Nest::Leaf;
            for _ in 0..500_000 {
                let m = crate::map::Map::<usize, Nest, 8>::new();
                let (m, _) = m.insert(0, v);
                v = Nest::M(m);
            }
            SLOT.with(|s| *s.borrow_mut() = Some(v));
            // dropped by SLOT's TLS destructor after thread exit
        })
        .expect("spawn")
        .join()
        .expect("teardown drop of deep nested map overflowed the stack");
}

#[cfg(feature = "pool")]
#[test]
fn test_panic_during_nested_map_drop() {
    use std::{
        panic::{catch_unwind, AssertUnwindSafe},
        sync::atomic::{AtomicUsize, Ordering},
    };
    static LIVE: AtomicUsize = AtomicUsize::new(0);
    struct Canary(bool);
    impl Canary {
        fn new(bomb: bool) -> Self {
            LIVE.fetch_add(1, Ordering::Relaxed);
            Canary(bomb)
        }
    }
    impl Clone for Canary {
        fn clone(&self) -> Self {
            Self::new(self.0)
        }
    }
    impl Drop for Canary {
        fn drop(&mut self) {
            LIVE.fetch_sub(1, Ordering::Relaxed);
            if self.0 && !std::thread::panicking() {
                panic!("canary bomb")
            }
        }
    }
    // constructed and dropped, never read — the fields exist for
    // their drop behavior
    #[allow(dead_code)]
    #[derive(Clone)]
    enum Nest {
        Leaf(Canary),
        M(crate::map::Map<usize, Nest, 8>, Canary),
    }
    // a bomb at the leaf, plus one every `stride` levels (0 = leaf only)
    let build = |levels: usize, stride: usize| {
        let mut v = Nest::Leaf(Canary::new(stride > 0));
        for i in 0..levels {
            let m = crate::map::Map::<usize, Nest, 8>::new();
            let (m, _) = m.insert(0, v);
            v = Nest::M(m, Canary::new(stride > 0 && i % stride == 0));
        }
        v
    };
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(move || {
            let v = build(100, 1000);
            assert!(catch_unwind(AssertUnwindSafe(|| drop(v))).is_err());
            assert_eq!(LIVE.load(Ordering::Relaxed), 0);
            let v = build(100_000, 200_000);
            assert!(catch_unwind(AssertUnwindSafe(|| drop(v))).is_err());
            assert_eq!(LIVE.load(Ordering::Relaxed), 0);
            let v = build(100_000, 500);
            assert!(catch_unwind(AssertUnwindSafe(|| drop(v))).is_err());
            assert_eq!(LIVE.load(Ordering::Relaxed), 0);
            drop(build(500_000, 0));
            assert_eq!(LIVE.load(Ordering::Relaxed), 0);
        })
        .expect("spawn")
        .join()
        .expect("panic during nested drop broke the drop machinery");
}

#[cfg(feature = "pool")]
#[test]
fn test_deeply_nested_map_drop_with_weak_refs() {
    #[allow(dead_code)]
    #[derive(Clone)]
    enum Nest {
        Leaf,
        M(crate::map::Map<usize, Nest, 8>),
    }
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            let mut weaks = alloc::vec::Vec::new();
            let mut v = Nest::Leaf;
            for _ in 0..100_000 {
                let (m, _) = crate::map::Map::<usize, Nest, 8>::new().insert(0, v);
                weaks.push(m.downgrade());
                v = Nest::M(m);
            }
            drop(v);
            assert!(weaks.iter().all(|w| w.upgrade().is_none()));
        })
        .expect("spawn")
        .join()
        .expect("deep nested map drop with weak refs overflowed the stack");
}

#[cfg(feature = "pool")]
#[test]
fn test_nested_map_drop_preserves_lifetimes_and_drop_order() {
    use core::{
        cell::{Cell, Ref, RefCell},
        future::Future,
        pin::Pin,
        task::{Context, Poll, Waker},
    };
    use std::{rc::Rc, sync::Arc, task::Wake};

    struct BorrowDrop<'a>(&'a Cell<usize>);
    impl Clone for BorrowDrop<'_> {
        fn clone(&self) -> Self {
            Self(self.0)
        }
    }
    impl Drop for BorrowDrop<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    struct LocalDrop(bool);
    impl Clone for LocalDrop {
        fn clone(&self) -> Self {
            Self(self.0)
        }
    }
    impl Drop for LocalDrop {
        fn drop(&mut self) {
            if self.0 {
                let local = Cell::new(0usize);
                let mut m = crate::map::Map::<usize, BorrowDrop<'_>, 4>::new();
                m.insert_cow(0, BorrowDrop(&local));
                drop(m);
                assert_eq!(local.get(), 1);
            }
        }
    }

    #[allow(dead_code)]
    #[derive(Clone)]
    enum NestLocal {
        Leaf(LocalDrop),
        M(crate::map::Map<usize, NestLocal, 4>),
    }

    struct YieldOnce(bool);
    impl Future for YieldOnce {
        type Output = ();
        fn poll(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<()> {
            if self.0 {
                Poll::Ready(())
            } else {
                self.0 = true;
                Poll::Pending
            }
        }
    }

    struct NoopWake;
    impl Wake for NoopWake {
        fn wake(self: Arc<Self>) {}
    }

    struct CloneRef<'a>(Ref<'a, usize>);
    impl Clone for CloneRef<'_> {
        fn clone(&self) -> Self {
            Self(Ref::clone(&self.0))
        }
    }

    struct GuardedOrder<'a> {
        map: Option<crate::map::Map<usize, CloneRef<'a>, 4>>,
        cell: &'a RefCell<usize>,
    }
    impl<'a> Clone for GuardedOrder<'a> {
        fn clone(&self) -> Self {
            Self {
                map: self.map.clone(),
                cell: self.cell,
            }
        }
    }
    impl Drop for GuardedOrder<'_> {
        fn drop(&mut self) {
            self.map = None;
            *self.cell.borrow_mut() += 1;
        }
    }

    #[allow(dead_code)]
    #[derive(Clone)]
    enum NestOrder<'a> {
        Leaf(GuardedOrder<'a>),
        M(crate::map::Map<usize, NestOrder<'a>, 4>),
    }

    struct AssertDroppedFirst(Cell<usize>);
    impl Drop for AssertDroppedFirst {
        fn drop(&mut self) {
            assert_eq!(self.0.get(), 1);
        }
    }

    #[allow(dead_code)]
    #[derive(Clone)]
    enum NestFut {
        Leaf(Rc<RefCell<Option<Pin<Box<dyn Future<Output = ()>>>>>>),
        M(crate::map::Map<usize, NestFut, 4>),
    }

    const DEPTH: usize = if cfg!(miri) { 300 } else { 10_000 };

    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            // 1. Stack-local borrow dropped inside a deep leaf Drop.
            let mut v = NestLocal::Leaf(LocalDrop(true));
            for _ in 0..DEPTH {
                let (m, _) = crate::map::Map::<usize, NestLocal, 4>::new().insert(0, v);
                v = NestLocal::M(m);
            }
            drop(v);

            // 2. Self-referential async fn future polled before any drop, then dropped deep.
            let mut fut: Pin<Box<dyn Future<Output = ()>>> = Box::pin(async move {
                let local = AssertDroppedFirst(Cell::new(0));
                let mut m = crate::map::Map::<usize, BorrowDrop<'_>, 4>::new();
                m.insert_cow(0, BorrowDrop(&local.0));
                YieldOnce(false).await;
                drop(m);
            });
            let waker = Waker::from(Arc::new(NoopWake));
            let mut cx = Context::from_waker(&waker);
            assert!(matches!(fut.as_mut().poll(&mut cx), Poll::Pending));
            let mut v = NestFut::Leaf(Rc::new(RefCell::new(Some(fut))));
            for _ in 0..DEPTH {
                let (m, _) = crate::map::Map::<usize, NestFut, 4>::new().insert(0, v);
                v = NestFut::M(m);
            }
            drop(v);

            // 3. Drop order: RefCell borrow in a map must release before the next statement.
            let cell = RefCell::new(0usize);
            let mut inner = crate::map::Map::<usize, CloneRef<'_>, 4>::new();
            inner.insert_cow(0, CloneRef(cell.borrow()));
            let mut v = NestOrder::Leaf(GuardedOrder {
                map: Some(inner),
                cell: &cell,
            });
            for _ in 0..DEPTH {
                let (m, _) =
                    crate::map::Map::<usize, NestOrder<'_>, 4>::new().insert(0, v);
                v = NestOrder::M(m);
            }
            drop(v);
            assert_eq!(*cell.borrow(), 1);
        })
        .expect("spawn")
        .join()
        .expect("nested map drop lifetime/order test failed");
}

mod structure {
    use crate::{
        map::{Map, NodeHandle, NodeRef},
        tests::{dedup_with, randvec},
    };
    use alloc::vec::Vec;
    use hashbrown::HashMap;

    type M = Map<i32, i32, 32>;

    /// A postorder instruction stream over a forest of shared trees:
    /// what a sharing-preserving codec writes.
    #[derive(Debug, PartialEq, Eq)]
    enum Op {
        Empty,
        Ref(usize),
        Node(Vec<(i32, i32)>),
    }

    struct Encoder {
        seen: HashMap<usize, (usize, NodeHandle<i32, i32, 32>)>,
        ops: Vec<Op>,
    }

    impl Encoder {
        fn tree(&mut self, n: Option<NodeRef<'_, i32, i32, 32>>) {
            let Some(n) = n else {
                return self.ops.push(Op::Empty);
            };
            if let Some((id, _)) = self.seen.get(&n.identity()) {
                return self.ops.push(Op::Ref(*id));
            }
            self.tree(n.left());
            self.tree(n.right());
            let id = self.seen.len();
            self.seen.insert(n.identity(), (id, n.keep()));
            self.ops
                .push(Op::Node(n.pairs().map(|(k, v)| (*k, *v)).collect()));
        }
    }

    fn decode(
        ops: &[Op],
        nodes: &mut Vec<NodeHandle<i32, i32, 32>>,
    ) -> Vec<Option<NodeHandle<i32, i32, 32>>> {
        let mut stack: Vec<Option<NodeHandle<i32, i32, 32>>> = Vec::new();
        for op in ops {
            match op {
                Op::Empty => stack.push(None),
                Op::Ref(id) => stack.push(Some(nodes[*id].clone())),
                Op::Node(pairs) => {
                    let right = stack.pop().unwrap();
                    let left = stack.pop().unwrap();
                    let h =
                        unsafe { NodeHandle::create(left, pairs.iter().copied(), right) };
                    nodes.push(h.clone());
                    stack.push(Some(h));
                }
            }
        }
        stack
    }

    #[test]
    fn round_trip_preserves_sharing() {
        let mut kv: Vec<i32> = randvec(5000);
        dedup_with(&mut kv, |i| i);
        kv.retain(|i| *i > i32::MIN && *i < i32::MAX);
        let m0: M = kv.iter().map(|i| (*i, *i)).collect();
        let k0 = m0.into_iter().next().unwrap().0 - 1;
        let k1 = m0.into_iter().next_back().unwrap().0 + 1;
        let (m1, _) = m0.insert(k0, k0);
        let (m2, _) = m1.insert(k1, k1);
        m0.invariant();
        m1.invariant();
        m2.invariant();
        for k in &kv {
            assert_eq!(Some(k), m2.get(k));
        }
        let maps = [m0, m1, m2];
        let mut enc = Encoder {
            seen: HashMap::new(),
            ops: Vec::new(),
        };
        let mut roots = Vec::new();
        for m in &maps {
            let at = enc.ops.len();
            enc.tree(m.root());
            roots.push(enc.ops.len() - at);
        }
        let defs = enc.ops.iter().filter(|o| matches!(o, Op::Node(_))).count();
        let refs = enc.ops.iter().filter(|o| matches!(o, Op::Ref(_))).count();
        assert_eq!(defs, enc.seen.len());
        assert!(refs > 0, "a one-key update must share most of the tree");
        let mut nodes = Vec::new();
        let decoded: Vec<M> = {
            let stack = decode(&enc.ops, &mut nodes);
            assert_eq!(stack.len(), maps.len());
            stack
                .into_iter()
                .map(|r| {
                    let m = M::from_root(r);
                    m.invariant();
                    m
                })
                .collect()
        };
        for (m, d) in maps.iter().zip(&decoded) {
            assert_eq!(m.len(), d.len());
            assert!(m.into_iter().eq(d.into_iter()));
            assert_eq!(d.get(&k0).copied(), m.get(&k0).copied());
            assert_eq!(d.get(&k1).copied(), m.get(&k1).copied());
            for k in &kv {
                assert_eq!(Some(k), d.get(k));
            }
        }
        // the decoded forest has the same sharing structure: encoding it
        // again yields the same instruction stream
        let mut again = Encoder {
            seen: HashMap::new(),
            ops: Vec::new(),
        };
        for d in &decoded {
            again.tree(d.root());
        }
        assert_eq!(again.ops, enc.ops);
        // and the decoded maps stay valid persistent maps
        let (d3, prev) = decoded[2].insert(k0, 9);
        assert_eq!(prev, Some(k0));
        assert_eq!(d3.get(&k0), Some(&9));
        assert_eq!(decoded[2].get(&k0), Some(&k0));
        assert_eq!(d3.len(), decoded[2].len());
    }

    #[test]
    fn empty_map_has_no_root() {
        let m: M = M::new();
        assert!(m.root().is_none());
        assert_eq!(M::from_root(None).len(), 0);
    }

    #[test]
    fn strong_count_counts_every_owner() {
        let m: M = (0..1000).map(|i| (i, i)).collect();
        assert_eq!(m.root().unwrap().strong_count(), 1);
        let copy = m.clone();
        assert_eq!(m.root().unwrap().strong_count(), 2);
        let handle = m.root().unwrap().keep();
        assert_eq!(m.root().unwrap().strong_count(), 3);
        drop((copy, handle));
        let (changed, _) = m.insert(5000, 0);
        // the new version shares the subtree its insert did not touch
        let shared = [m.root().unwrap().left(), m.root().unwrap().right()]
            .iter()
            .flatten()
            .filter(|n| n.strong_count() > 1)
            .count();
        assert!(shared > 0);
        drop(changed);
        assert!([m.root().unwrap().left(), m.root().unwrap().right()]
            .iter()
            .flatten()
            .all(|n| n.strong_count() == 1));
    }
}

/// `Iter` and `IterMut` driven from both ends, over every kind of range. The
/// `IterMut` walk keeps every reference it returns and writes through each one
/// again after the walk is over. Only Miri sees an aliasing mistake there, and
/// these are small enough for it:
///
///     cargo +nightly miri test --lib iter_ends
///
/// with and without `MIRIFLAGS=-Zmiri-tree-borrows`, and `--features pool`.
mod iter_ends {
    use crate::map::{Map, NodeRef};
    use alloc::{collections::BTreeSet, vec::Vec};
    use core::{
        cell::Cell,
        ops::{
            Bound::{self, Excluded, Included, Unbounded},
            RangeBounds,
        },
    };

    type M = Map<i32, i32, 4>;
    type Range = (Bound<i32>, Bound<i32>);

    #[derive(Clone, Copy, Debug)]
    enum Order {
        /// this many from the front, the rest from the back
        FrontThenBack(usize),
        /// this many from the back, the rest from the front
        BackThenFront(usize),
        Alternate,
    }

    fn in_range(k: i32, (lo, hi): Range) -> bool {
        let above = match lo {
            Unbounded => true,
            Included(lo) => k >= lo,
            Excluded(lo) => k > lo,
        };
        let below = match hi {
            Unbounded => true,
            Included(hi) => k <= hi,
            Excluded(hi) => k < hi,
        };
        above && below
    }

    /// The map `2 * i => i` for `i` below `len`
    fn map(len: i32) -> M {
        (0..len).map(|i| (2 * i, i)).collect()
    }

    /// Take the keys `expect` from `it` in `order`, handing each value to `f` as
    /// it comes, and return the values.
    fn drive<'a, I, V>(
        mut it: I,
        expect: &[i32],
        order: Order,
        mut f: impl FnMut(i32, &mut V),
    ) -> Vec<V>
    where
        I: DoubleEndedIterator<Item = (&'a i32, V)>,
    {
        let mut held = Vec::new();
        let (mut front, mut back) = (0, expect.len());
        while front < back {
            let from_front = match order {
                Order::FrontThenBack(n) => held.len() < n,
                Order::BackThenFront(n) => held.len() >= n,
                Order::Alternate => held.len() % 2 == 0,
            };
            let (k, mut v) = if from_front {
                front += 1;
                let (k, v) = it.next().unwrap();
                assert_eq!(*k, expect[front - 1]);
                (k, v)
            } else {
                back -= 1;
                let (k, v) = it.next_back().unwrap();
                assert_eq!(*k, expect[back]);
                (k, v)
            };
            f(*k, &mut v);
            held.push(v);
        }
        for _ in 0..2 {
            assert!(it.next().is_none());
            assert!(it.next_back().is_none());
        }
        held
    }

    /// Walk `range` of `map(len)` with `Iter`, then with `IterMut`, adding 2 to
    /// every value in it.
    fn walk(len: i32, shared: bool, range: Range, order: Order) {
        let mut m = map(len);
        let orig = if shared { Some(m.clone()) } else { None };
        let expect: Vec<i32> = (0..len)
            .map(|i| 2 * i)
            .filter(|k| in_range(*k, range))
            .collect();
        drive(m.range(range), &expect, order, |k, v| {
            assert_eq!(**v, k / 2)
        });
        let held = drive(m.range_mut_cow(range), &expect, order, |k, v| {
            assert_eq!(**v, k / 2);
            **v += 1
        });
        for v in held {
            *v += 1
        }
        m.invariant();
        assert_eq!(m.len(), len as usize);
        for (k, v) in &m {
            assert_eq!(*v, *k / 2 + if in_range(*k, range) { 2 } else { 0 });
        }
        if let Some(orig) = orig {
            orig.invariant();
            assert_eq!(orig.len(), len as usize);
            for (k, v) in &orig {
                assert_eq!(*v, *k / 2);
            }
        }
    }

    #[test]
    fn meet_at_every_element() {
        let lens: &[i32] = if cfg!(miri) {
            &[0, 1, 4, 5, 11, 23]
        } else {
            &[0, 1, 4, 5, 11, 23, 64, 257]
        };
        for &len in lens {
            for shared in [false, true] {
                walk(len, shared, (Unbounded, Unbounded), Order::Alternate);
                for n in 0..=len as usize {
                    walk(len, shared, (Unbounded, Unbounded), Order::FrontThenBack(n));
                    walk(len, shared, (Unbounded, Unbounded), Order::BackThenFront(n));
                }
            }
        }
    }

    #[test]
    fn meet_inside_a_range() {
        let (len, at): (i32, &[i32]) = if cfg!(miri) {
            (11, &[-1, 7, 8, 20])
        } else {
            (40, &[-1, 0, 7, 8, 9, 33, 34, 78, 79])
        };
        let mut bounds = Vec::from([Unbounded]);
        for &k in at {
            bounds.extend([Included(k), Excluded(k)]);
        }
        let mut shared = false;
        for &lo in &bounds {
            for &hi in &bounds {
                let range = (lo, hi);
                let n = (0..len).filter(|i| in_range(2 * i, range)).count();
                for order in [
                    Order::Alternate,
                    Order::FrontThenBack(n / 2),
                    Order::BackThenFront(n / 2),
                    Order::FrontThenBack(n),
                    Order::BackThenFront(n),
                ] {
                    walk(len, shared, range, order);
                    shared = !shared;
                }
            }
        }
    }

    /// A range that is one of two, whichever `turn` says each time the walk
    /// looks at a bound
    struct Moving<'a> {
        ranges: [Range; 2],
        looks: Cell<usize>,
        turn: &'a dyn Fn(usize) -> bool,
    }

    impl Moving<'_> {
        fn now(&self) -> &Range {
            self.looks.set(self.looks.get() + 1);
            &self.ranges[(self.turn)(self.looks.get()) as usize]
        }
    }

    impl RangeBounds<i32> for Moving<'_> {
        fn start_bound(&self) -> Bound<&i32> {
            self.now().0.as_ref()
        }

        fn end_bound(&self) -> Bound<&i32> {
            self.now().1.as_ref()
        }
    }

    /// Take from both ends of `m.range_mut_cow(range)` in `order` until both
    /// are done, keeping every `&mut` it yields, and check that it yielded no
    /// element twice. `step` is told the number of each call before it is made.
    fn no_element_twice(len: i32, range: Moving, order: Order, step: impl Fn(usize)) {
        let mut m = map(len);
        let mut it = m.range_mut_cow(range);
        let mut held = Vec::new();
        let (mut calls, mut done) = (0, [false; 2]);
        while done != [true; 2] {
            let from_front = match order {
                Order::FrontThenBack(n) => calls < n,
                Order::BackThenFront(n) => calls >= n,
                Order::Alternate => calls % 2 == 0,
            };
            step(calls);
            calls += 1;
            let elt = if from_front {
                it.next()
            } else {
                it.next_back()
            };
            match elt {
                Some(elt) => held.push(elt),
                None => done[from_front as usize] = true,
            }
            if calls > 4 * len as usize + 8 {
                done = [true; 2]
            }
        }
        let mut seen = BTreeSet::new();
        for (k, v) in held {
            assert!(seen.insert(*k), "{} was yielded twice", k);
            *v += 1
        }
        m.invariant();
        for (k, v) in &m {
            assert_eq!(*v, *k / 2 + seen.contains(k) as i32);
        }
    }

    /// `RangeBounds` and `Ord` are safe to implement, so one that answers
    /// differently from call to call may make a walk yield anything but two
    /// `&mut` to one element.
    #[test]
    fn bounds_that_move_yield_no_element_twice() {
        let (len, at): (i32, &[i32]) = if cfg!(miri) {
            (11, &[8])
        } else {
            (23, &[7, 8, 30])
        };
        let mut bounds = Vec::from([Unbounded]);
        for &k in at {
            bounds.extend([Included(k), Excluded(k)]);
        }
        for &lo in &bounds {
            for &hi in &bounds {
                for &lo1 in &bounds {
                    for &hi1 in &bounds {
                        let ranges = [(lo, hi), (lo1, hi1)];
                        for n in 0..=len as usize {
                            let turned = Cell::new(false);
                            for order in [
                                Order::FrontThenBack(n),
                                Order::BackThenFront(n),
                                Order::Alternate,
                            ] {
                                turned.set(false);
                                let range = Moving {
                                    ranges,
                                    looks: Cell::new(0),
                                    turn: &|_| turned.get(),
                                };
                                no_element_twice(len, range, order, |calls| {
                                    turned.set(calls >= n)
                                });
                            }
                        }
                        for period in [1, 2, 3, 5, 7] {
                            for order in [
                                Order::FrontThenBack(len as usize / 2),
                                Order::BackThenFront(len as usize / 2),
                                Order::Alternate,
                            ] {
                                let range = Moving {
                                    ranges,
                                    looks: Cell::new(0),
                                    turn: &|looks| looks / period % 2 == 1,
                                };
                                no_element_twice(len, range, order, |_| ());
                            }
                        }
                    }
                }
            }
        }
    }

    fn nodes(
        n: Option<NodeRef<'_, i32, i32, 4>>,
        depth: usize,
        f: &mut impl FnMut(usize, usize),
    ) {
        if let Some(n) = n {
            f(n.identity(), depth);
            nodes(n.left(), depth + 1, f);
            nodes(n.right(), depth + 1, f);
        }
    }

    /// `IterMut` copies every node it enters, so the nodes a map does not share
    /// with the one it was cloned from are the ones a walk entered. To reach one
    /// element that is the path to its node, and the next node the walk would
    /// go to.
    #[test]
    fn seek_enters_one_path() {
        let len = if cfg!(miri) { 96 } else { 4096 };
        let orig = map(len);
        let (mut theirs, mut height) = (BTreeSet::new(), 0);
        nodes(orig.root(), 1, &mut |id, depth| {
            theirs.insert(id);
            height = height.max(depth);
        });
        let entered = |m: &M| {
            let mut entered = 0;
            nodes(m.root(), 1, &mut |id, _| {
                entered += !theirs.contains(&id) as usize
            });
            entered
        };
        let last = 2 * len - 2;
        for k in [-1, 0, 1, len - 1, len, last - 1, last, last + 1] {
            let ge = (k.max(0) + 1) / 2 * 2;
            let le = k.min(last).div_euclid(2) * 2;
            let mut m = orig.clone();
            assert_eq!(
                m.range_mut_cow(k..).next().map(|(k, _)| *k),
                Some(ge).filter(|k| *k <= last)
            );
            assert!(entered(&m) <= height + 1, "{k}..: {}", entered(&m));
            let mut m = orig.clone();
            assert_eq!(
                m.range_mut_cow(..=k).next_back().map(|(k, _)| *k),
                Some(le).filter(|k| *k >= 0)
            );
            assert!(entered(&m) <= height + 1, "..={k}: {}", entered(&m));
            for from_front in [true, false] {
                let mut m = orig.clone();
                let mut it = m.range_mut_cow(k..=k);
                let elt = if from_front {
                    it.next()
                } else {
                    it.next_back()
                };
                assert_eq!(
                    elt.map(|(k, _)| *k),
                    Some(k).filter(|k| ge == le && *k == ge)
                );
                assert!(entered(&m) <= height + 1, "{k}..={k}: {}", entered(&m));
            }
        }
    }

    /// Once one end has said the walk is over the other says so too, without
    /// another look at the bounds.
    #[test]
    fn an_end_that_is_done_ends_the_other() {
        let len = if cfg!(miri) { 23 } else { 257 };
        let last = 2 * len - 2;
        let mut ranges = Vec::from([
            (Unbounded, Unbounded),
            (Unbounded, Excluded(0)),
            (Excluded(last), Unbounded),
            (Included(len), Included(len + 9)),
        ]);
        for k in (0..last).step_by(if cfg!(miri) { 6 } else { 2 }) {
            ranges.extend([
                (Included(k), Excluded(k)),
                (Excluded(k), Excluded(k + 2)),
                (Included(k + 1), Included(k + 1)),
                (Included(k), Included(k + 2)),
            ]);
        }
        for range in ranges {
            for front_first in [true, false] {
                let looks = Cell::new(0);
                let turn = |n| {
                    looks.set(n);
                    false
                };
                let mut m = map(len);
                let mut it = m.range_mut_cow(Moving {
                    ranges: [range; 2],
                    looks: Cell::new(0),
                    turn: &turn,
                });
                if front_first {
                    while it.next().is_some() {}
                } else {
                    while it.next_back().is_some() {}
                }
                let before = looks.get();
                for _ in 0..2 {
                    assert!(if front_first {
                        it.next_back().is_none()
                    } else {
                        it.next().is_none()
                    });
                }
                assert_eq!(looks.get(), before, "{range:?}, front {front_first}");
            }
        }
    }
}

mod contract {
    use crate::map::Map;
    use alloc::{collections::BTreeMap, vec::Vec};
    use core::sync::atomic::{AtomicIsize, Ordering::SeqCst};

    type M = Map<i32, i32, 4>;

    /// A node holds two keys and no values, so its size depends on which of
    /// the two parameters is zero sized
    #[cfg(feature = "pool")]
    #[test]
    fn a_zero_sized_key_has_pools_of_its_own() {
        use crate::{avl::Node, chunk::Chunk, ptr::ArcMode, set::Set};
        use poolshark::IsoPoolable;
        assert_ne!(
            <Node<(), u64, ArcMode, 8> as IsoPoolable>::DISCRIMINANT,
            <Node<u64, (), ArcMode, 8> as IsoPoolable>::DISCRIMINANT
        );
        assert_ne!(
            <Chunk<(), u64, ArcMode, 8> as IsoPoolable>::DISCRIMINANT,
            <Chunk<u64, (), ArcMode, 8> as IsoPoolable>::DISCRIMINANT
        );
        drop(core::iter::once(((), 1)).collect::<Map<(), u64, 8>>());
        let s: Set<u64, 8> = (0..3).collect();
        assert!(s.into_iter().copied().eq(0..3));
    }

    #[test]
    fn update_of_an_absent_key_changes_nothing_else() {
        for len in [0, 1, 2, 4, 5, 9, 40] {
            let m: M = (0..len).map(|i| (2 * i, i)).collect();
            for k in -1..=2 * len {
                let cur = m.get(&k).copied();
                let (kept, prev) =
                    m.update(k, (), |_, (), cur| cur.map(|(k, v)| (*k, *v)));
                kept.invariant();
                assert_eq!((&kept, prev), (&m, cur), "keep {k} of {len}");
                let mut cow = m.clone();
                let prev = cow.update_cow(k, (), |_, (), cur| cur.map(|(k, v)| (*k, *v)));
                cow.invariant();
                assert_eq!((&cow, prev), (&m, cur), "keep {k} of {len}, cow");

                let removed = m.remove(&k).0;
                let (gone, prev) = m.update(k, (), |_, (), _| None);
                gone.invariant();
                assert_eq!((&gone, prev), (&removed, cur), "drop {k} of {len}");
                let mut cow = m.clone();
                let prev = cow.update_cow(k, (), |_, (), _| None);
                cow.invariant();
                assert_eq!((&cow, prev), (&removed, cur), "drop {k} of {len}, cow");
            }
        }
    }

    /// Every value of `a` is 0 and of `b` is 1, and the callback answers 2
    #[test]
    fn set_operations_pass_the_value_of_self_first() {
        for (na, nb, step) in [
            (0, 5, 1),
            (5, 0, 1),
            (6, 6, 1),
            (300, 10, 1),
            (10, 300, 1),
            (300, 300, 1),
            (300, 100, 3),
            (40, 900, 7),
        ] {
            let a: M = (0..na).map(|k| (k, 0)).collect();
            let b: M = (0..nb).map(|k| (k * step, 1)).collect();
            let shared = a.into_iter().filter(|(k, _)| b.get(k).is_some()).count();
            let mut calls = 0;
            let mut f = |k: &i32, v0: &i32, v1: &i32| {
                assert_eq!((a.get(k), b.get(k)), (Some(v0), Some(v1)));
                calls += 1;
                Some(2)
            };
            let union = a.union(&b, &mut f);
            let intersect = a.intersect(&b, &mut f);
            let diff = a.diff(&b, &mut f);
            assert_eq!(calls, 3 * shared, "{na} {nb} {step}");
            let merged = |k: &i32| match (a.get(k), b.get(k)) {
                (Some(_), Some(_)) => 2,
                (Some(v), None) | (None, Some(v)) => *v,
                (None, None) => unreachable!(),
            };
            let model = |keys: &mut dyn Iterator<Item = i32>| {
                keys.map(|k| (k, merged(&k))).collect::<BTreeMap<_, _>>()
            };
            let got = |m: &M| {
                m.into_iter()
                    .map(|(k, v)| (*k, *v))
                    .collect::<BTreeMap<_, _>>()
            };
            let (ka, kb) = (0..na, (0..nb).map(|k| k * step));
            assert_eq!(got(&union), model(&mut ka.clone().chain(kb)));
            assert_eq!(
                got(&intersect),
                model(&mut ka.clone().filter(|k| b.get(k).is_some()))
            );
            assert_eq!(got(&diff), model(&mut ka.clone()));
            for m in [union, intersect, diff] {
                m.invariant()
            }
        }
    }

    /// An update that leaves the map as it was, and a walk of a range with
    /// nothing in it, clone no value, whether the map is shared or not.
    #[test]
    fn what_changes_nothing_clones_no_value() {
        static CLONES: AtomicIsize = AtomicIsize::new(0);
        #[derive(Debug)]
        struct Counted;
        impl Clone for Counted {
            fn clone(&self) -> Self {
                CLONES.fetch_add(1, SeqCst);
                Counted
            }
        }
        type C = Map<i32, Counted, 4>;
        fn clones(f: impl FnOnce()) -> isize {
            let before = CLONES.load(SeqCst);
            f();
            CLONES.load(SeqCst) - before
        }
        for len in [1, 2, 3, 4, 5, 9, 40] {
            let mut one_by_one = C::new();
            for i in 0..len {
                one_by_one.insert_cow(2 * i, Counted);
            }
            let collected: C = (0..len).map(|i| (2 * i, Counted)).collect();
            for m in [one_by_one, collected] {
                for k in (-1..=2 * len).filter(|k| m.get(k).is_none()) {
                    let n = clones(|| drop(m.update(k, (), |_, (), _| None)));
                    assert_eq!(n, 0, "update of {k} in {len}");
                    let mut cow = m.clone();
                    let n = clones(|| drop(cow.update_cow(k, (), |_, (), _| None)));
                    assert_eq!(n, 0, "update_cow of {k} in {len}");
                    let n = clones(|| {
                        let mut it = cow.range_mut_cow(k..=k);
                        assert!(it.next().is_none() && it.next_back().is_none())
                    });
                    assert_eq!(n, 0, "range_mut_cow of {k} in {len}");
                }
            }
        }
    }

    #[test]
    fn the_last_of_duplicate_keys_wins() {
        let pairs: Vec<(i32, i32)> = (0..200).map(|i| (i * 7 % 23, i)).collect();
        let model: BTreeMap<i32, i32> = pairs.iter().copied().collect();
        let mut one_by_one = M::new();
        for (k, v) in pairs.iter().copied() {
            one_by_one.insert_cow(k, v);
        }
        for m in [
            pairs.iter().copied().collect::<M>(),
            M::new().insert_many(pairs.iter().copied()),
            M::new().update_many(pairs.iter().copied(), |k, v, _| Some((k, v))),
            one_by_one,
        ] {
            m.invariant();
            assert!(m.into_iter().eq(&model));
        }
    }

    #[test]
    fn a_weak_reference_keeps_no_value_alive() {
        static LIVE: AtomicIsize = AtomicIsize::new(0);
        struct Canary;
        impl Canary {
            fn new() -> Self {
                LIVE.fetch_add(1, SeqCst);
                Canary
            }
        }
        impl Clone for Canary {
            fn clone(&self) -> Self {
                Self::new()
            }
        }
        impl Drop for Canary {
            fn drop(&mut self) {
                LIVE.fetch_sub(1, SeqCst);
            }
        }
        let map = || {
            (0..50)
                .map(|i| (i, Canary::new()))
                .collect::<Map<i32, Canary, 4>>()
        };

        let m = map();
        let weak = m.downgrade();
        assert_eq!(LIVE.load(SeqCst), 50);
        drop(m);
        assert_eq!(LIVE.load(SeqCst), 0);
        assert!(weak.upgrade().is_none());

        let mut m = map();
        let weak = m.downgrade();
        m.insert_cow(50, Canary::new());
        assert_eq!(LIVE.load(SeqCst), 51);
        assert!(weak.upgrade().is_none());
        drop(m);
        assert_eq!(LIVE.load(SeqCst), 0);
    }

    #[test]
    fn weak_set_ref_aliases_match_set_aliases() {
        use crate::set::{SetL, SetM, SetS, WeakSetRefL, WeakSetRefM, WeakSetRefS};
        let s: SetS<i32> = SetS::new().insert(1).0;
        let ws: WeakSetRefS<i32> = s.downgrade();
        assert_eq!(ws.upgrade().unwrap().len(), 1);
        let m: SetM<i32> = SetM::new().insert(1).0;
        let wm: WeakSetRefM<i32> = m.downgrade();
        assert_eq!(wm.upgrade().unwrap().len(), 1);
        let l: SetL<i32> = SetL::new().insert(1).0;
        let wl: WeakSetRefL<i32> = l.downgrade();
        assert_eq!(wl.upgrade().unwrap().len(), 1);
    }

    #[test]
    fn unsized_queries_and_diff_without_debug() {
        use crate::set::Set;
        use alloc::string::{String, ToString};

        let mut m: Map<String, i32, 4> = Map::new();
        m.insert_cow("foo".to_string(), 1);
        assert_eq!(m["foo"], 1);
        m["foo"] = 2;
        assert_eq!(m["foo"], 2);
        let (m2, prev) = m.remove("foo");
        assert_eq!(prev, Some(2));
        assert_eq!(m2.len(), 0);
        assert_eq!(m.remove_cow("foo"), Some(2));
        assert_eq!(m.len(), 0);

        let mut s: Set<String, 4> = Set::new();
        s.insert_cow("foo".to_string());
        let (s2, removed) = s.remove("foo");
        assert!(removed);
        assert_eq!(s2.len(), 0);
        assert!(s.remove_cow("foo"));
        assert_eq!(s.len(), 0);

        #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
        struct NoDebug(i32);
        let a: Map<NoDebug, NoDebug, 4> = Map::new().insert(NoDebug(1), NoDebug(10)).0;
        let b: Map<NoDebug, NoDebug, 4> = Map::new().insert(NoDebug(1), NoDebug(20)).0;
        assert_eq!(a.diff(&b, |_, _, _| None).len(), 0);
        let sa: Set<NoDebug, 4> = Set::new().insert(NoDebug(1)).0;
        let sb: Set<NoDebug, 4> = Set::new().insert(NoDebug(1)).0;
        assert_eq!(sa.diff(&sb).len(), 0);
    }
}

/// What a map does when a key's or a value's `Drop` or `Clone` panics
mod unwind {
    extern crate std;
    use crate::map::{Map, NodeRef};
    use core::{
        cmp::Ordering,
        sync::atomic::{AtomicUsize, Ordering::Relaxed},
    };
    use std::{
        panic::{catch_unwind, AssertUnwindSafe},
        sync::Mutex,
    };

    static LIVE: AtomicUsize = AtomicUsize::new(0);
    static ARMED: AtomicUsize = AtomicUsize::new(usize::MAX);
    /// how many more clones succeed
    static FUSE: AtomicUsize = AtomicUsize::new(usize::MAX);
    /// the tests here share the counters above
    static ONE_AT_A_TIME: Mutex<()> = Mutex::new(());

    /// Counted while alive. Every copy of the armed one panics in `drop`
    /// unless the thread is panicking already, and `clone` panics when the
    /// fuse runs out
    #[derive(Debug)]
    struct Canary(usize);

    impl Canary {
        fn new(id: usize) -> Self {
            LIVE.fetch_add(1, Relaxed);
            Canary(id)
        }
    }

    impl Clone for Canary {
        fn clone(&self) -> Self {
            match FUSE.load(Relaxed) {
                usize::MAX => (),
                0 => {
                    FUSE.store(usize::MAX, Relaxed);
                    panic!("canary {} clone", self.0)
                }
                left => FUSE.store(left - 1, Relaxed),
            }
            Self::new(self.0)
        }
    }

    impl Drop for Canary {
        fn drop(&mut self) {
            LIVE.fetch_sub(1, Relaxed);
            if ARMED.load(Relaxed) == self.0 && !std::thread::panicking() {
                panic!("canary {}", self.0)
            }
        }
    }

    impl PartialEq for Canary {
        fn eq(&self, other: &Self) -> bool {
            self.0 == other.0
        }
    }

    impl Eq for Canary {}

    impl PartialOrd for Canary {
        fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
            Some(self.cmp(other))
        }
    }

    impl Ord for Canary {
        fn cmp(&self, other: &Self) -> Ordering {
            self.0.cmp(&other.0)
        }
    }

    /// Each update of a shared map, with the panic moved through every clone
    /// it makes. What the map holds after a panic is not checked, only that
    /// everything is dropped once.
    #[test]
    fn a_panic_in_a_clone_strands_nothing() {
        const LEN: usize = 40;
        type M = Map<Canary, Canary, 4>;
        let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
        fn c(id: usize) -> Canary {
            Canary::new(id)
        }
        let ops: [fn(&mut M); 9] = [
            |m| drop(m.insert_cow(c(LEN + 1), c(0))),
            |m| drop(m.remove_cow(&c(LEN))),
            |m| *m.get_or_insert_cow(c(LEN + 1), || c(0)) = c(1),
            |m| *m = m.insert(c(LEN + 1), c(0)).0,
            |m| *m = m.remove(&c(LEN)).0,
            |m| *m = m.insert_many((0..8).map(|k| (c(2 * k + 1), c(k)))),
            |m| m.iter_mut_cow().for_each(drop),
            |m| m.range_mut_cow(c(LEN / 2)..c(LEN)).rev().for_each(drop),
            |m| {
                let mut it = m.iter_mut_cow();
                while it.next().is_some() && it.next_back().is_some() {}
            },
        ];
        for (i, op) in ops.iter().enumerate() {
            let mut fuse = 0;
            loop {
                let mut m: M = (0..LEN).map(|k| (c(2 * k), c(k))).collect();
                let shared = m.clone();
                FUSE.store(fuse, Relaxed);
                let done = catch_unwind(AssertUnwindSafe(|| op(&mut m))).is_ok();
                FUSE.store(usize::MAX, Relaxed);
                shared.invariant();
                assert_eq!(shared.len(), LEN);
                drop((m, shared));
                assert_eq!(LIVE.load(Relaxed), 0, "op {i}, fuse {fuse}");
                if done {
                    break;
                }
                fuse += 1;
            }
            assert!(fuse > 0, "op {} cloned nothing", i);
        }
    }

    /// A map that shares a node's chunk with another map drops, of that node,
    /// only its two keys, so one of those is the first to panic. `touch` is the
    /// key whose value the map replaces, to have nodes of its own.
    #[test]
    fn a_panic_in_the_drop_of_a_nodes_key_strands_nothing() {
        const LEN: usize = if cfg!(miri) { 24 } else { 100 };
        type M = Map<Canary, Canary, 4>;
        fn own_keys(
            n: Option<NodeRef<'_, Canary, Canary, 4>>,
            touch: usize,
            f: &mut impl FnMut(usize),
        ) {
            if let Some(n) = n.filter(|n| n.strong_count() == 1) {
                if n.pairs().all(|(k, _)| k.0 != touch) {
                    let mut keys = n.pairs().map(|(k, _)| k.0);
                    f(keys.next().unwrap());
                    keys.last().into_iter().for_each(&mut *f)
                }
                own_keys(n.left(), touch, f);
                own_keys(n.right(), touch, f);
            }
        }
        let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
        let mut first = 0;
        for touch in [0, LEN / 2, LEN - 1] {
            for armed in 0..LEN {
                let shared: M = (0..LEN)
                    .map(|k| (Canary::new(k), Canary::new(LEN + k)))
                    .collect();
                let mut m = shared.clone();
                drop(m.insert_cow(Canary::new(touch), Canary::new(2 * LEN)));
                let mut is_a_nodes_key = false;
                own_keys(m.root(), touch, &mut |k| is_a_nodes_key |= k == armed);
                ARMED.store(armed, Relaxed);
                let caught = catch_unwind(AssertUnwindSafe(|| drop(m)));
                ARMED.store(usize::MAX, Relaxed);
                if is_a_nodes_key {
                    assert!(caught.is_err(), "armed {}, touch {}", armed, touch);
                    first += 1
                }
                shared.invariant();
                assert_eq!(shared.len(), LEN);
                drop(shared);
                assert_eq!(LIVE.load(Relaxed), 0, "armed {armed}, touch {touch}");
            }
        }
        assert!(first > 0);
    }

    #[test]
    fn a_panic_in_a_drop_strands_nothing() {
        const LEN: usize = 100;
        let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
        // keys are 0..LEN and values LEN..2 * LEN
        for armed in [0, LEN / 2, LEN - 1, LEN, LEN + LEN / 2, 2 * LEN - 1] {
            for weak in [false, true] {
                let m: Map<Canary, Canary, 4> = (0..LEN)
                    .map(|k| (Canary::new(k), Canary::new(LEN + k)))
                    .collect();
                let weak = weak.then(|| m.downgrade());
                ARMED.store(armed, Relaxed);
                let caught = catch_unwind(AssertUnwindSafe(|| drop(m)));
                ARMED.store(usize::MAX, Relaxed);
                assert!(caught.is_err());
                assert_eq!(
                    LIVE.load(Relaxed),
                    0,
                    "armed {armed}, weak {}",
                    weak.is_some()
                );
            }
        }
    }

    #[test]
    fn a_panic_in_cow_removal_leaves_a_valid_tree() {
        use crate::map::NodeHandle;
        type M = Map<Canary, Canary, 4>;
        type H = NodeHandle<Canary, Canary, 4>;
        let _one = ONE_AT_A_TIME.lock().unwrap_or_else(|e| e.into_inner());
        let build = || {
            let left = Some(unsafe {
                H::create(None, [(Canary::new(0), Canary::new(10))], None)
            });
            let right = Some(unsafe {
                H::create(None, [(Canary::new(2), Canary::new(12))], None)
            });
            M::from_root(Some(unsafe {
                H::create(left, [(Canary::new(1), Canary::new(11))], right)
            }))
        };

        for op in [
            |m: &mut M| drop(m.remove_cow(&Canary::new(1))),
            |m: &mut M| drop(m.update_cow(Canary::new(1), (), |_, _, _| None)),
        ] {
            let mut m = build();
            FUSE.store(0, Relaxed);
            let caught = catch_unwind(AssertUnwindSafe(|| op(&mut m)));
            FUSE.store(usize::MAX, Relaxed);
            assert!(caught.is_err());
            m.invariant();
            let (m2, _) = m.insert(Canary::new(3), Canary::new(13));
            m2.invariant();
            drop((m, m2));
            assert_eq!(LIVE.load(Relaxed), 0);
        }
    }
}

/// Removals that take more than one level off a subtree at once. The trees
/// are built node by node, so a subtree can be as thin and its chunks as
/// sparse as the invariant allows.
mod balance {
    use crate::map::{Map, NodeHandle};
    use alloc::vec::Vec;
    use rand::{thread_rng, Rng};

    type M = Map<i32, i32, 4>;
    type H = NodeHandle<i32, i32, 4>;

    /// A full tree of `height` with full chunks, of the keys after `*last`
    fn full(height: u32, last: &mut i32) -> Option<H> {
        if height == 0 {
            return None;
        }
        let left = full(height - 1, last);
        let pairs: Vec<_> = (0..4)
            .map(|_| {
                *last += 1;
                (*last, *last)
            })
            .collect();
        let right = full(height - 1, last);
        Some(unsafe { H::create(left, pairs, right) })
    }

    /// The keys 1, 2 and 3 in three nodes one under the other, left of a
    /// root whose right subtree is a full tree of height 5
    fn thin_left() -> M {
        let one = |k, right| Some(unsafe { H::create(None, [(k, k)], right) });
        let left = one(1, one(2, one(3, None)));
        let mut last = 13;
        let right = full(5, &mut last);
        let m = M::from_root(Some(unsafe {
            H::create(left, (10..14).map(|k| (k, k)), right)
        }));
        m.invariant();
        m
    }

    #[test]
    fn a_batch_empties_a_subtree() {
        let m = thin_left();
        let n = m.remove_many([1, 2, 3]);
        n.invariant();
        assert!(n.into_iter().eq(m.range(10..)));
        let n = m.update_many((1..=3).map(|k| (k, ())), |_, (), _| None);
        n.invariant();
        assert!(n.into_iter().eq(m.range(10..)));
    }

    #[test]
    fn a_removal_compacts_a_subtree() {
        let m = thin_left();
        for k in 1..=3 {
            let (n, prev) = m.remove(&k);
            n.invariant();
            assert_eq!(prev, Some(k));
            assert_eq!(n.len(), m.len() - 1);
            let mut n = m.clone();
            assert_eq!(n.remove_cow(&k), Some(k));
            n.invariant();
            let (n, prev) = m.update(k, (), |_, (), _| None);
            n.invariant();
            assert_eq!(prev, Some(k));
            let mut n = m.clone();
            assert_eq!(n.update_cow(k, (), |_, (), _| None), Some(k));
            n.invariant();
        }
    }

    /// Thin a map out one key at a time, then take runs of keys out of it
    fn thin_then_remove_runs<const SIZE: usize>() {
        let mut rng = thread_rng();
        let len: i32 = if cfg!(miri) { 120 } else { 3000 };
        let mut m: Map<i32, i32, SIZE> = (0..len).map(|k| (k, k)).collect();
        let keep = rng.gen_range(2..8);
        let cow = rng.gen_bool(0.5);
        for k in (0..len).filter(|k| k % keep != 0) {
            if cow {
                m.remove_cow(&k);
            } else {
                m = m.remove(&k).0;
            }
        }
        m.invariant();
        while m.len() > 0 {
            let k = rng.gen_range(0..len);
            match rng.gen_range(0..3) {
                0 => m = m.remove_many(k..k + rng.gen_range(1..=3 * keep * SIZE as i32)),
                1 => m = m.remove(&k).0,
                _ => drop(m.remove_cow(&k)),
            }
            m.invariant();
        }
    }

    #[test]
    fn thin_then_remove_runs_4() {
        for _ in 0..if cfg!(miri) { 1 } else { 40 } {
            thin_then_remove_runs::<4>()
        }
    }

    #[test]
    fn thin_then_remove_runs_8() {
        for _ in 0..if cfg!(miri) { 1 } else { 40 } {
            thin_then_remove_runs::<8>()
        }
    }
}

mod non_total_ord {
    use crate::map::Map;
    use core::cmp::Ordering;

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct Bad(i64);

    impl PartialOrd for Bad {
        fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
            Some(self.cmp(other))
        }
    }

    impl Ord for Bad {
        fn cmp(&self, other: &Self) -> Ordering {
            match ((self
                .0
                .wrapping_mul(2654435761)
                .wrapping_add(other.0.wrapping_mul(40503))
                .wrapping_add(self.0.wrapping_mul(other.0).wrapping_mul(977)))
                / 13)
                % 3
            {
                0 => Ordering::Less,
                1 | -1 => Ordering::Greater,
                _ => Ordering::Equal,
            }
        }
    }

    fn exercise<const SIZE: usize>() {
        let mut m: Map<Bad, i64, SIZE> = Map::new();
        let mut n: Map<Bad, i64, SIZE> = Map::new();
        let mut mc: Map<Bad, i64, SIZE> = Map::new();
        let mut nc: Map<Bad, i64, SIZE> = Map::new();
        m = m.insert(Bad(100000), 0).0;
        n = n.insert(Bad(100000), 0).0;
        mc.insert_cow(Bad(100000), 0);
        nc.insert_cow(Bad(100000), 0);
        for i in 0..200 {
            m = m.insert(Bad(i), i).0;
            n = n.insert(Bad(i * 31 + 7), i).0;
            mc.insert_cow(Bad(i), i);
            nc.insert_cow(Bad(i * 31 + 7), i);
        }
        assert!(m.len() > 0);
        assert!(mc.len() > 0);
        let u = m.union(&n, |_, _, v1| Some(*v1));
        assert!(u.len() > 0);
        for i in 0..50 {
            m = m.remove(&Bad(i)).0;
            mc.remove_cow(&Bad(i));
        }
    }

    #[test]
    fn non_total_ord_updates_and_union_do_not_panic() {
        exercise::<4>();
        exercise::<64>();
    }

    #[test]
    fn non_total_ord_full_chunk_endpoint_errors_do_not_panic() {
        #[derive(Clone, Copy, Debug)]
        struct NanAs(f64, Ordering);
        impl PartialEq for NanAs {
            fn eq(&self, other: &Self) -> bool {
                self.0.to_bits() == other.0.to_bits()
            }
        }
        impl Eq for NanAs {}
        impl PartialOrd for NanAs {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }
        impl Ord for NanAs {
            fn cmp(&self, other: &Self) -> Ordering {
                self.0.partial_cmp(&other.0).unwrap_or(self.1)
            }
        }

        // Full chunk [1.0, 2.0, 3.0, NaN]; inserting 5.0 hits binary_search Err(SIZE).
        let mut m: Map<NanAs, i32, 4> = Map::new();
        for x in [f64::NAN, 3.0, 2.0, 1.0] {
            m = m.insert(NanAs(x, Ordering::Less), 0).0;
        }
        assert_eq!(m.len(), 4);
        let m2 = m.insert(NanAs(5.0, Ordering::Less), 1).0;
        assert_eq!(m2.len(), 5);
        let mut mc = m.clone();
        mc.insert_cow(NanAs(5.0, Ordering::Less), 1);
        assert_eq!(mc.len(), 5);

        // Full chunk [NaN, 1.0, 2.0, 3.0]; inserting 0.0 hits binary_search Err(0).
        let mut m: Map<NanAs, i32, 4> = Map::new();
        for x in [f64::NAN, 1.0, 2.0, 3.0] {
            m = m.insert(NanAs(x, Ordering::Greater), 0).0;
        }
        assert_eq!(m.len(), 4);
        let m2 = m.insert(NanAs(0.0, Ordering::Greater), 1).0;
        assert_eq!(m2.len(), 5);
        let mut mc = m.clone();
        mc.insert_cow(NanAs(0.0, Ordering::Greater), 1);
        assert_eq!(mc.len(), 5);
    }

    #[test]
    fn non_total_ord_compact_overflow_does_not_panic() {
        let mut m: Map<Bad, i64, 128> = Map::new();
        for i in 0..600 {
            m = m.insert(Bad(i), i).0;
        }
        assert!(m.len() > 0);
        for i in 0..600 {
            m = m.remove(&Bad(i)).0;
        }
    }
}

mod rc_tests {
    use crate::rc::{
        map::{Map as RcMap, MapM as RcMapM, NodeHandle as RcNodeHandle},
        set::{Set as RcSet, SetM as RcSetM},
    };
    use alloc::{rc::Rc, vec::Vec};
    use core::{cell::Cell, iter::FromIterator};

    #[test]
    fn rc_map_crud_cow_and_snapshots() {
        type M = RcMap<i32, i32, 4>;
        let mut m = M::new();
        for i in 0..100 {
            let (m2, prev) = m.insert(i, i * 10);
            assert_eq!(prev, None);
            m = m2;
        }
        m.invariant();
        assert_eq!(m.len(), 100);
        assert_eq!(m.strong_count(), 1);
        assert_eq!(m.weak_count(), 0);

        let snap = m.clone();
        assert_eq!(m.strong_count(), 2);
        let weak = m.downgrade();
        assert_eq!(m.weak_count(), 1);
        assert_eq!(weak.upgrade().as_ref(), Some(&snap));

        for i in 0..50 {
            assert_eq!(m.insert_cow(i, i * 100), Some(i * 10));
        }
        for i in 50..75 {
            assert_eq!(m.remove_cow(&i), Some(i * 10));
        }
        *m.get_mut_cow(&99).unwrap() = -1;
        *m.get_or_insert_cow(200, || 2000) += 1;
        *m.get_or_default_cow(201) = 42;
        m[&98] = -2;
        m.invariant();
        snap.invariant();

        assert_eq!(snap.len(), 100);
        assert_eq!(snap.get(&0), Some(&0));
        assert_eq!(snap.get(&50), Some(&500));
        assert_eq!(snap.get(&99), Some(&990));

        assert_eq!(m.get(&1), Some(&100));
        assert_eq!(m.get(&50), None);
        assert_eq!(m.get(&98), Some(&-2));
        assert_eq!(m.get(&99), Some(&-1));
        assert_eq!(m.get(&200), Some(&2001));
        assert_eq!(m.get(&201), Some(&42));

        drop(snap);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn rc_map_range_and_iter_mut_cow() {
        type M = RcMap<i32, i32, 4>;
        let mut m: M = (0..60).map(|i| (i, i)).collect();
        let snap = m.clone();

        let fwd: Vec<_> = m.range(10..20).map(|(&k, &v)| (k, v)).collect();
        let rev: Vec<_> = m.range(10..20).rev().map(|(&k, &v)| (k, v)).collect();
        assert_eq!(fwd, (10..20).map(|i| (i, i)).collect::<Vec<_>>());
        assert_eq!(rev, (10..20).rev().map(|i| (i, i)).collect::<Vec<_>>());

        let mut it = m.range_mut_cow(10..30);
        while let Some((&k, v)) = it.next() {
            *v += 1000;
            if let Some((&kb, vb)) = it.next_back() {
                assert!(kb > k);
                *vb += 2000;
            }
        }
        m.invariant();
        for i in 0..60 {
            assert_eq!(snap.get(&i), Some(&i));
            let expected = if (10..20).contains(&i) {
                i + 1000
            } else if (20..30).contains(&i) {
                i + 2000
            } else {
                i
            };
            assert_eq!(m.get(&i), Some(&expected));
        }
    }

    #[test]
    fn rc_map_set_ops_and_node_handles() {
        type M = RcMap<i32, i32, 4>;
        let a: M = (0..40).map(|k| (k, 1)).collect();
        let b: M = (20..60).map(|k| (k, 2)).collect();
        let u = a.union(&b, |_, v0, v1| Some(v0 + v1));
        let inter = a.intersect(&b, |_, v0, v1| Some(v0 + v1));
        let d = a.diff(&b, |_, _, _| None);
        u.invariant();
        inter.invariant();
        d.invariant();
        assert_eq!(u.len(), 60);
        assert_eq!(inter.len(), 20);
        assert_eq!(d.len(), 20);
        assert_eq!(u.get(&25), Some(&3));
        assert_eq!(inter.get(&25), Some(&3));
        assert_eq!(d.get(&10), Some(&1));
        assert_eq!(d.get(&25), None);

        fn rebuild(
            n: Option<crate::rc::map::NodeRef<'_, i32, i32, 4>>,
        ) -> Option<RcNodeHandle<i32, i32, 4>> {
            let n = n?;
            let left = rebuild(n.left());
            let right = rebuild(n.right());
            let pairs: Vec<_> = n.pairs().map(|(&k, &v)| (k, v)).collect();
            Some(unsafe { RcNodeHandle::create(left, pairs, right) })
        }
        let cloned_tree = M::from_root(rebuild(u.root()));
        cloned_tree.invariant();
        assert_eq!(cloned_tree, u);

        let root_ref = u.root().unwrap();
        let kept = root_ref.keep();
        assert_eq!(kept.view().identity(), root_ref.identity());
        assert_eq!(kept.view().strong_count(), 2);
    }

    #[test]
    fn rc_non_send_values_and_set() {
        #[derive(Clone, Debug)]
        struct LocalCell(Rc<Cell<i32>>);
        impl PartialEq for LocalCell {
            fn eq(&self, other: &Self) -> bool {
                self.0.get() == other.0.get()
            }
        }
        impl Eq for LocalCell {}
        impl PartialOrd for LocalCell {
            fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
                Some(self.cmp(other))
            }
        }
        impl Ord for LocalCell {
            fn cmp(&self, other: &Self) -> core::cmp::Ordering {
                self.0.get().cmp(&other.0.get())
            }
        }

        let mut m: RcMapM<i32, LocalCell> = RcMapM::new();
        let c = LocalCell(Rc::new(Cell::new(7)));
        m.insert_cow(1, c.clone());
        c.0.set(99);
        assert_eq!(m.get(&1).unwrap().0.get(), 99);

        let s0: RcSet<i32, 4> = RcSet::from_iter(0..30);
        let s1: RcSet<i32, 4> = RcSet::from_iter(15..45);
        assert_eq!(s0.union(&s1).len(), 45);
        assert_eq!(s0.intersect(&s1).len(), 15);
        assert_eq!(s0.diff(&s1).len(), 15);
        let w = s0.downgrade();
        assert_eq!(w.upgrade().as_ref(), Some(&s0));
        drop(s0);
        assert!(w.upgrade().is_none());

        let mut sc: RcSetM<LocalCell> = RcSetM::new();
        assert!(!sc.insert_cow(LocalCell(Rc::new(Cell::new(1)))));
        assert!(sc.insert_cow(LocalCell(Rc::new(Cell::new(1)))));
        assert!(sc.contains(&LocalCell(Rc::new(Cell::new(1)))));
        assert!(sc.remove_cow(&LocalCell(Rc::new(Cell::new(1)))));
        assert_eq!(sc.len(), 0);
    }

    #[cfg(feature = "serde")]
    #[test]
    fn rc_serde_roundtrip() {
        let m: RcMapM<i32, i32> = (0..100).map(|i| (i, i * 3)).collect();
        let json = serde_json::to_string(&m).unwrap();
        let m2: RcMapM<i32, i32> = serde_json::from_str(&json).unwrap();
        assert_eq!(m, m2);

        let s: RcSetM<i32> = (0..100).collect();
        let json = serde_json::to_string(&s).unwrap();
        let s2: RcSetM<i32> = serde_json::from_str(&json).unwrap();
        assert_eq!(s, s2);
    }

    #[cfg(feature = "rayon")]
    #[test]
    fn rc_into_par_iter() {
        use rayon::prelude::*;
        let m: RcMapM<i32, i32> = (0..200).map(|i| (i, i)).collect();
        let sum: i32 = (&m).into_par_iter().map(|(_, &v)| v).sum();
        assert_eq!(sum, (0..200).sum::<i32>());

        let s: RcSetM<i32> = (0..200).collect();
        let ssum: i32 = (&s).into_par_iter().copied().sum();
        assert_eq!(ssum, (0..200).sum::<i32>());
    }

    #[cfg(feature = "pool")]
    #[test]
    fn pool_discriminants_are_distinct_across_modes() {
        use crate::{
            avl::Node,
            chunk::Chunk,
            map::Map as ArcMap,
            ptr::{ArcMode, RcMode},
        };
        use poolshark::IsoPoolable;

        assert_ne!(
            <Node<u64, u64, ArcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Node<u64, u64, RcMode, 4> as IsoPoolable>::DISCRIMINANT,
        );
        assert_ne!(
            <Chunk<u64, u64, ArcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Chunk<u64, u64, RcMode, 4> as IsoPoolable>::DISCRIMINANT,
        );

        // Interleave Arc and Rc allocations of the same (K, V, SIZE) on one thread.
        for round in 0..20u64 {
            let a: ArcMap<u64, u64, 4> = (0..32).map(|i| (i, i + round)).collect();
            let r: RcMap<u64, u64, 4> = (0..32).map(|i| (i, i + round + 1)).collect();
            assert_eq!(a.get(&15), Some(&(15 + round)));
            assert_eq!(r.get(&15), Some(&(15 + round + 1)));
            drop(a);
            drop(r);
        }
    }
}

#[cfg(feature = "gc")]
mod gc_tests {
    use crate::gc::{
        map::{
            Map as GcMap, MapM as GcMapM, NodeHandle as GcNodeHandle,
            WeakMapRef as GcWeakMapRef,
        },
        set::{Set as GcSet, SetM as GcSetM, WeakSetRef as GcWeakSetRef},
    };
    use core::{
        cmp::Ordering,
        sync::atomic::{AtomicUsize, Ordering as AOrd},
    };
    use std::sync::Arc as StdArc;
    use trashpit::{Gc, GcMutex, Trace, TraceResult, Visitor};

    fn assert_send_sync<T: Send + Sync>() {}

    struct DropToken(StdArc<AtomicUsize>);

    impl DropToken {
        fn new(counter: &StdArc<AtomicUsize>) -> Self {
            counter.fetch_add(1, AOrd::SeqCst);
            Self(counter.clone())
        }
    }

    impl Clone for DropToken {
        fn clone(&self) -> Self {
            self.0.fetch_add(1, AOrd::SeqCst);
            Self(self.0.clone())
        }
    }

    impl Drop for DropToken {
        fn drop(&mut self) {
            self.0.fetch_sub(1, AOrd::SeqCst);
        }
    }

    unsafe impl Trace for DropToken {
        const MAY_CYCLE: bool = false;
        fn is_acyclic(&self) -> bool {
            true
        }
        fn trace(&self, _visitor: &mut Visitor<'_>) -> TraceResult {
            Ok(())
        }
    }

    #[derive(Clone)]
    enum DynVal {
        Int(#[allow(dead_code)] i32),
        Cycle(
            Gc<GcMutex<Option<GcMap<i32, DynVal, 4>>>>,
            #[allow(dead_code)] DropToken,
        ),
    }

    impl core::fmt::Debug for DynVal {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            match self {
                DynVal::Int(i) => write!(f, "Int({})", i),
                DynVal::Cycle(_, _) => write!(f, "Cycle"),
            }
        }
    }

    unsafe impl Trace for DynVal {
        const MAY_CYCLE: bool = true;

        fn is_acyclic(&self) -> bool {
            match self {
                DynVal::Int(_) => true,
                DynVal::Cycle(g, _) => g.is_acyclic(),
            }
        }

        fn trace(&self, visitor: &mut Visitor<'_>) -> TraceResult {
            match self {
                DynVal::Int(_) => Ok(()),
                DynVal::Cycle(g, _) => g.trace(visitor),
            }
        }
    }

    #[derive(Clone)]
    struct CyclicKey {
        id: i32,
        back: Gc<GcMutex<Option<GcSet<CyclicKey, 4>>>>,
        _token: DropToken,
    }

    impl PartialEq for CyclicKey {
        fn eq(&self, other: &Self) -> bool {
            self.id == other.id
        }
    }
    impl Eq for CyclicKey {}
    impl PartialOrd for CyclicKey {
        fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
            Some(self.cmp(other))
        }
    }
    impl Ord for CyclicKey {
        fn cmp(&self, other: &Self) -> Ordering {
            self.id.cmp(&other.id)
        }
    }

    unsafe impl Trace for CyclicKey {
        const MAY_CYCLE: bool = true;

        fn is_acyclic(&self) -> bool {
            self.back.is_acyclic()
        }

        fn trace(&self, visitor: &mut Visitor<'_>) -> TraceResult {
            self.back.trace(visitor)
        }
    }

    #[test]
    fn gc_static_properties() {
        assert_send_sync::<GcMapM<u64, String>>();
        assert_send_sync::<GcSetM<u64>>();
        assert_send_sync::<GcWeakMapRef<u64, String, 512>>();
        assert_send_sync::<GcWeakSetRef<u64, 512>>();
        assert_send_sync::<GcNodeHandle<u64, String, 512>>();
        assert_send_sync::<GcMap<i32, DynVal, 4>>();
        assert_send_sync::<GcSet<CyclicKey, 4>>();

        const {
            assert!(!<GcMapM<u64, String> as Trace>::MAY_CYCLE);
            assert!(!<GcSetM<u64> as Trace>::MAY_CYCLE);
            assert!(<GcMap<i32, DynVal, 4> as Trace>::MAY_CYCLE);
            assert!(<GcSet<CyclicKey, 4> as Trace>::MAY_CYCLE);
            assert!(!<GcWeakMapRef<i32, DynVal, 4> as Trace>::MAY_CYCLE);
            assert!(!<GcWeakSetRef<CyclicKey, 4> as Trace>::MAY_CYCLE);
        }
    }

    #[test]
    fn gc_crud_cow_set_ops_and_handles() {
        type M = GcMap<i32, i32, 4>;
        let mut m: M = (0..80).map(|i| (i, i)).collect();
        m.invariant();
        let snap = m.clone();
        let weak = m.downgrade();
        assert_eq!(m.strong_count(), 2);
        assert_eq!(m.weak_count(), 1);
        assert_eq!(weak.upgrade().as_ref(), Some(&snap));

        for i in 0..40 {
            m.insert_cow(i, i * 2);
        }
        for i in 40..60 {
            assert_eq!(m.remove_cow(&i), Some(i));
        }
        for (_, v) in m.range_mut_cow(60..80) {
            *v += 10;
        }
        m.invariant();
        snap.invariant();
        assert_eq!(snap.len(), 80);
        assert_eq!(m.len(), 60);
        assert_eq!(m.get(&10), Some(&20));
        assert_eq!(m.get(&50), None);
        assert_eq!(m.get(&70), Some(&80));

        let other: M = (30..100).map(|i| (i, 1)).collect();
        let u = m.union(&other, |_, v0, v1| Some(v0 + v1));
        let inter = m.intersect(&other, |_, v0, v1| Some(v0 + v1));
        let d = m.diff(&other, |_, _, _| None);
        u.invariant();
        inter.invariant();
        d.invariant();

        let root_id = u.root().unwrap().identity();
        let kept = u.root().unwrap().keep();
        assert_eq!(kept.view().identity(), root_id);
        assert_eq!(M::from_root(Some(kept)), u);

        drop(snap);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn gc_dynamic_acyclicity_tracking() {
        type M = GcMap<i32, DynVal, 4>;
        let live = StdArc::new(AtomicUsize::new(0));

        let mut m = M::new();
        assert!(m.is_acyclic());

        for i in 0..40 {
            m = m.insert(i, DynVal::Int(i)).0;
            assert!(m.is_acyclic(), "persistent insert {} must stay acyclic", i);
        }
        for i in 40..80 {
            m.insert_cow(i, DynVal::Int(i));
            assert!(m.is_acyclic(), "cow insert {} must stay acyclic", i);
        }
        for i in 0..20 {
            m.remove_cow(&i);
            assert!(m.is_acyclic(), "cow remove {} must stay acyclic", i);
        }
        assert!(m.remove(&25).0.is_acyclic());

        let cyc_val = DynVal::Cycle(Gc::new(GcMutex::new(None)), DropToken::new(&live));
        let (m_cyc, _) = m.insert(100, cyc_val.clone());
        assert!(!m_cyc.is_acyclic());
        assert!(m.is_acyclic());
        let (m_clean, _) = m_cyc.remove(&100);
        assert!(m_clean.is_acyclic());

        let mut m_cow_cyc = m.clone();
        m_cow_cyc.insert_cow(100, cyc_val.clone());
        assert!(!m_cow_cyc.is_acyclic());

        // `get_mut_cow` and `range_mut_cow` hand out `&mut V`, so they must
        // conservatively clear `ACYCLIC` along the mutated spine.
        let mut m_mut = m.clone();
        assert!(m_mut.is_acyclic());
        *m_mut.get_mut_cow(&50).unwrap() = cyc_val.clone();
        assert!(!m_mut.is_acyclic());

        let mut m_iter = m.clone();
        assert!(m_iter.is_acyclic());
        for (&k, v) in m_iter.range_mut_cow(50..55) {
            if k == 52 {
                *v = cyc_val.clone();
            }
        }
        assert!(!m_iter.is_acyclic());

        drop((cyc_val, m_cyc, m_clean, m_cow_cyc, m_mut, m_iter, m));
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
    }

    #[test]
    fn gc_get_mut_cow_miss_and_in_place_cow_restore_acyclic() {
        type M = GcMap<i32, DynVal, 4>;
        let live = StdArc::new(AtomicUsize::new(0));
        let slot = Gc::new(GcMutex::new(None));

        let mut m: M = (0..200).map(|i| (i, DynVal::Int(i))).collect();
        assert!(m.is_acyclic());

        // `get_mut_cow` miss preserves ACYCLIC on both unique and shared maps.
        assert!(m.get_mut_cow(&9999).is_none());
        assert!(m.is_acyclic());
        let snap = m.clone();
        assert!(m.get_mut_cow(&-1).is_none());
        assert!(m.is_acyclic());
        assert!(snap.is_acyclic());
        drop(snap);

        // Acyclic edit via `get_mut_cow` clears ACYCLIC, then in-place
        // `insert_cow` or `remove_cow` touching that chunk restores it.
        *m.get_mut_cow(&42).unwrap() = DynVal::Int(420);
        assert!(!m.is_acyclic());
        m.insert_cow(42, DynVal::Int(421));
        assert!(m.is_acyclic());
        m.invariant();

        *m.get_mut_cow(&100).unwrap() = DynVal::Int(1000);
        assert!(!m.is_acyclic());
        assert!(m.remove_cow(&100).is_some());
        assert!(m.is_acyclic());
        m.invariant();

        // Replacing or removing a genuinely cyclic value in-place restores ACYCLIC.
        m.insert_cow(50, DynVal::Cycle(slot.clone(), DropToken::new(&live)));
        assert!(!m.is_acyclic());
        m.insert_cow(50, DynVal::Int(50));
        assert!(m.is_acyclic());
        m.invariant();

        m.insert_cow(50, DynVal::Cycle(slot.clone(), DropToken::new(&live)));
        assert!(!m.is_acyclic());
        assert!(m.remove_cow(&50).is_some());
        assert!(m.is_acyclic());
        m.invariant();

        drop((m, slot));
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
    }

    #[test]
    fn gc_refresh_acyclic_recovers_after_mut_edits_and_respects_cycles_and_sharing() {
        type M = GcMap<i32, DynVal, 4>;
        let live = StdArc::new(AtomicUsize::new(0));

        let mut m: M = (0..200).map(|i| (i, DynVal::Int(i))).collect();
        assert!(m.is_acyclic());

        // After `get_mut_cow` storing an acyclic value, `refresh_acyclic` restores the flag.
        *m.get_mut_cow(&17).unwrap() = DynVal::Int(170);
        assert!(!m.is_acyclic());
        m.refresh_acyclic();
        assert!(m.is_acyclic());
        m.invariant();

        // After `iter_mut_cow` with no writes, `refresh_acyclic` restores the flag.
        for _ in m.iter_mut_cow() {}
        assert!(!m.is_acyclic());
        m.refresh_acyclic();
        assert!(m.is_acyclic());
        m.invariant();

        // After `range_mut_cow` with acyclic writes, `refresh_acyclic` restores the flag.
        for (_, v) in m.range_mut_cow(50..120) {
            *v = DynVal::Int(999);
        }
        assert!(!m.is_acyclic());
        m.refresh_acyclic();
        assert!(m.is_acyclic());
        m.invariant();

        // Shared unflagged map: `refresh_acyclic` must not clone shared nodes,
        // and must recover once the clone is dropped (even with a dirty-buffer pin).
        *m.get_mut_cow(&77).unwrap() = DynVal::Int(770);
        assert!(!m.is_acyclic());
        let snap = m.clone();
        let root_id = m.root().unwrap().identity();
        m.refresh_acyclic();
        assert_eq!(m.root().unwrap().identity(), root_id);
        assert!(!m.is_acyclic());
        drop(snap);
        m.refresh_acyclic();
        assert!(m.is_acyclic());
        m.invariant();

        // Genuinely cyclic value: `refresh_acyclic` must keep ACYCLIC false and
        // allow full cycle collection.
        let weak = {
            let slot = Gc::new(GcMutex::new(None));
            *m.get_mut_cow(&88).unwrap() =
                DynVal::Cycle(slot.clone(), DropToken::new(&live));
            m.refresh_acyclic();
            assert!(!m.is_acyclic());
            m.invariant();
            *slot.lock() = Some(m.clone());
            let w = m.downgrade();
            drop(m);
            w
        };
        assert!(live.load(AOrd::SeqCst) > 0);
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
        assert!(weak.upgrade().is_none());

        // Set `refresh_acyclic` smoke test.
        let mut s: GcSet<i32, 8> = (0..32).collect();
        s.refresh_acyclic();
        assert!(s.is_acyclic());
    }

    #[test]
    fn gc_collects_value_cycles_in_deep_map() {
        type M = GcMap<i32, DynVal, 4>;
        let live = StdArc::new(AtomicUsize::new(0));

        let weak = {
            let slot = Gc::new(GcMutex::new(None));
            let mut m = M::new();
            for i in 0..60 {
                m.insert_cow(i, DynVal::Int(i));
            }
            // Place cycles at the root/leaf/middle of a multi-level tree.
            m.insert_cow(0, DynVal::Cycle(slot.clone(), DropToken::new(&live)));
            m.insert_cow(30, DynVal::Cycle(slot.clone(), DropToken::new(&live)));
            m.insert_cow(59, DynVal::Cycle(slot.clone(), DropToken::new(&live)));
            *slot.lock() = Some(m.clone());
            assert!(!m.is_acyclic());
            m.downgrade()
        };

        assert!(live.load(AOrd::SeqCst) > 0);
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn gc_collects_cycle_installed_via_get_mut_cow_and_iter_mut_cow() {
        type M = GcMap<i32, DynVal, 4>;
        let live = StdArc::new(AtomicUsize::new(0));

        // 1. Cycle installed into a previously-acyclic map via `get_mut_cow`.
        let weak1 = {
            let mut m: M = (0..40).map(|i| (i, DynVal::Int(i))).collect();
            assert!(m.is_acyclic());
            let slot = Gc::new(GcMutex::new(None));
            *m.get_mut_cow(&17).unwrap() =
                DynVal::Cycle(slot.clone(), DropToken::new(&live));
            *slot.lock() = Some(m.clone());
            m.downgrade()
        };
        assert!(live.load(AOrd::SeqCst) > 0);
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
        assert!(weak1.upgrade().is_none());

        // 2. Cycle installed into a previously-acyclic map via `range_mut_cow`.
        let weak2 = {
            let mut m: M = (0..40).map(|i| (i, DynVal::Int(i))).collect();
            assert!(m.is_acyclic());
            let slot = Gc::new(GcMutex::new(None));
            for (&k, v) in m.range_mut_cow(10..30) {
                if k == 23 {
                    *v = DynVal::Cycle(slot.clone(), DropToken::new(&live));
                }
            }
            *slot.lock() = Some(m.clone());
            m.downgrade()
        };
        assert!(live.load(AOrd::SeqCst) > 0);
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
        assert!(weak2.upgrade().is_none());
    }

    #[test]
    fn gc_collects_key_cycles_in_set_including_min_max_keys() {
        let live = StdArc::new(AtomicUsize::new(0));

        let weak = {
            let slot: Gc<GcMutex<Option<GcSet<CyclicKey, 4>>>> =
                Gc::new(GcMutex::new(None));
            let mut s: GcSet<CyclicKey, 4> = GcSet::new();
            for i in 0..40 {
                s.insert_cow(CyclicKey {
                    id: i,
                    back: slot.clone(),
                    _token: DropToken::new(&live),
                });
            }
            *slot.lock() = Some(s.clone());
            assert!(!s.is_acyclic());
            s.downgrade()
        };

        assert!(live.load(AOrd::SeqCst) > 0);
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn gc_collects_cycle_through_node_handle() {
        #[derive(Clone)]
        struct HandleVal(
            Gc<GcMutex<Option<GcNodeHandle<i32, HandleVal, 4>>>>,
            #[allow(dead_code)] DropToken,
        );

        unsafe impl Trace for HandleVal {
            const MAY_CYCLE: bool = true;
            fn is_acyclic(&self) -> bool {
                self.0.is_acyclic()
            }
            fn trace(&self, visitor: &mut Visitor<'_>) -> TraceResult {
                self.0.trace(visitor)
            }
        }

        let live = StdArc::new(AtomicUsize::new(0));
        let weak = {
            let slot = Gc::new(GcMutex::new(None));
            let mut m: GcMap<i32, HandleVal, 4> = GcMap::new();
            for i in 0..20 {
                m.insert_cow(i, HandleVal(slot.clone(), DropToken::new(&live)));
            }
            *slot.lock() = Some(m.root().unwrap().keep());
            m.downgrade()
        };

        assert!(live.load(AOrd::SeqCst) > 0);
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
        assert!(weak.upgrade().is_none());
    }

    #[cfg(feature = "serde")]
    #[test]
    fn gc_serde_roundtrip() {
        let m: GcMapM<i32, i32> = (0..100).map(|i| (i, i * 5)).collect();
        let json = serde_json::to_string(&m).unwrap();
        let m2: GcMapM<i32, i32> = serde_json::from_str(&json).unwrap();
        assert_eq!(m, m2);

        let s: GcSetM<i32> = (0..100).collect();
        let json = serde_json::to_string(&s).unwrap();
        let s2: GcSetM<i32> = serde_json::from_str(&json).unwrap();
        assert_eq!(s, s2);
    }

    #[cfg(feature = "rayon")]
    #[test]
    fn gc_rayon_par_iter() {
        use rayon::prelude::*;
        let m: GcMapM<i32, i32> = (0..1000).into_par_iter().map(|i| (i, i * 2)).collect();
        assert_eq!(m.len(), 1000);
        let sum: i32 = (&m).into_par_iter().map(|(_, &v)| v).sum();
        assert_eq!(sum, (0..1000).map(|i| i * 2).sum::<i32>());

        let s: GcSetM<i32> = (0..1000).into_par_iter().collect();
        assert_eq!(s.len(), 1000);
        let ssum: i32 = (&s).into_par_iter().copied().sum();
        assert_eq!(ssum, (0..1000).sum::<i32>());
    }

    #[cfg(feature = "pool")]
    #[test]
    fn gc_pool_isolation_and_isomorphic_acyclic_to_cyclic_reuse() {
        use crate::{
            avl::Node,
            chunk::Chunk,
            map::Map as ArcMap,
            ptr::{ArcMode, GcMode, RcMode},
            rc::map::Map as RcMap,
        };
        use poolshark::IsoPoolable;

        // All 6 (Node/Chunk x Arc/Rc/Gc) discriminants must be pairwise distinct.
        let discs = [
            <Node<u64, u64, ArcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Node<u64, u64, RcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Node<u64, u64, GcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Chunk<u64, u64, ArcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Chunk<u64, u64, RcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Chunk<u64, u64, GcMode, 4> as IsoPoolable>::DISCRIMINANT,
        ];
        for i in 0..discs.len() {
            assert!(discs[i].is_some());
            for j in (i + 1)..discs.len() {
                assert_ne!(discs[i], discs[j], "collision between {} and {}", i, j);
            }
        }

        // Exact same (size, align) as (u64, u64) on 64-bit so IsoPoolable reuses
        // GcBox allocations dropped from an acyclic GcMap<u64, u64, 4> inside a
        // cyclic GcMap<u64, ThinCycle, 4>!
        type ThinSlot = Gc<GcMutex<Option<(GcMap<usize, ThinCycle, 4>, DropToken)>>>;
        #[derive(Clone)]
        struct ThinCycle(ThinSlot);

        unsafe impl Trace for ThinCycle {
            const MAY_CYCLE: bool = true;
            fn is_acyclic(&self) -> bool {
                self.0.is_acyclic()
            }
            fn trace(&self, visitor: &mut Visitor<'_>) -> TraceResult {
                self.0.trace(visitor)
            }
        }

        assert_eq!(
            core::mem::size_of::<ThinCycle>(),
            core::mem::size_of::<usize>()
        );
        assert_eq!(
            <Node<usize, usize, GcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Node<usize, ThinCycle, GcMode, 4> as IsoPoolable>::DISCRIMINANT,
        );
        assert_eq!(
            <Chunk<usize, usize, GcMode, 4> as IsoPoolable>::DISCRIMINANT,
            <Chunk<usize, ThinCycle, GcMode, 4> as IsoPoolable>::DISCRIMINANT,
        );

        let live = StdArc::new(AtomicUsize::new(0));
        for round in 0..8usize {
            // Populate the thread-local pools with acyclic Arc, Rc, and Gc maps.
            let a: ArcMap<usize, usize, 4> = (0..40).map(|i| (i, i)).collect();
            let r: RcMap<usize, usize, 4> = (0..40).map(|i| (i, i)).collect();
            let g: GcMap<usize, usize, 4> = (0..40).map(|i| (i, i)).collect();
            assert_eq!(a.len(), 40);
            assert_eq!(r.len(), 40);
            assert_eq!(g.len(), 40);
            drop((a, r, g));

            // Now build a cyclic GcMap that reuses the freshly pooled GcBox nodes
            // and chunks (which came from an acyclic usize map!).
            let weak = {
                let slot = Gc::new(GcMutex::new(None));
                let mut m: GcMap<usize, ThinCycle, 4> = GcMap::new();
                for i in 0..40usize {
                    m.insert_cow(i + round * 100, ThinCycle(slot.clone()));
                }
                assert!(!m.is_acyclic());
                *slot.lock() = Some((m.clone(), DropToken::new(&live)));
                m.downgrade()
            };

            trashpit::collect();
            assert_eq!(live.load(AOrd::SeqCst), 0, "leaked on round {}", round);
            assert!(weak.upgrade().is_none());
        }
    }

    #[test]
    fn gc_update_cow_panic_after_cyclic_insert_still_clears_acyclic_and_collects() {
        use std::panic::{catch_unwind, AssertUnwindSafe};

        struct BombKey {
            id: i32,
            countdown: StdArc<AtomicUsize>,
        }
        impl Clone for BombKey {
            fn clone(&self) -> Self {
                Self {
                    id: self.id,
                    countdown: self.countdown.clone(),
                }
            }
        }
        impl Drop for BombKey {
            fn drop(&mut self) {
                let prev = self.countdown.load(AOrd::SeqCst);
                if prev > 0
                    && self
                        .countdown
                        .compare_exchange(prev, prev - 1, AOrd::SeqCst, AOrd::SeqCst)
                        .is_ok()
                    && prev == 1
                {
                    panic!("bomb key drop");
                }
            }
        }
        impl PartialEq for BombKey {
            fn eq(&self, other: &Self) -> bool {
                self.id == other.id
            }
        }
        impl Eq for BombKey {}
        impl PartialOrd for BombKey {
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                Some(self.cmp(other))
            }
        }
        impl Ord for BombKey {
            fn cmp(&self, other: &Self) -> Ordering {
                self.id.cmp(&other.id)
            }
        }
        unsafe impl Trace for BombKey {
            const MAY_CYCLE: bool = false;
            fn is_acyclic(&self) -> bool {
                true
            }
            fn trace(&self, _visitor: &mut Visitor<'_>) -> TraceResult {
                Ok(())
            }
        }

        #[derive(Clone)]
        enum V {
            Int(#[allow(dead_code)] i32),
            Cycle(
                Gc<GcMutex<Option<GcMap<BombKey, V, 4>>>>,
                #[allow(dead_code)] DropToken,
            ),
        }
        unsafe impl Trace for V {
            const MAY_CYCLE: bool = true;
            fn is_acyclic(&self) -> bool {
                match self {
                    V::Int(_) => true,
                    V::Cycle(g, _) => g.is_acyclic(),
                }
            }
            fn trace(&self, visitor: &mut Visitor<'_>) -> TraceResult {
                match self {
                    V::Int(_) => Ok(()),
                    V::Cycle(g, _) => g.trace(visitor),
                }
            }
        }

        let live = StdArc::new(AtomicUsize::new(0));
        let bomb = StdArc::new(AtomicUsize::new(0));
        let inactive = StdArc::new(AtomicUsize::new(0));
        let key = |id, flag: &StdArc<AtomicUsize>| BombKey {
            id,
            countdown: flag.clone(),
        };

        let weak = {
            let mut m: GcMap<BombKey, V, 4> = GcMap::new();
            for i in 0..40 {
                let f = if i == 0 { &bomb } else { &inactive };
                m.insert_cow(key(i, f), V::Int(i));
            }
            assert!(m.is_acyclic());

            let slot = Gc::new(GcMutex::new(None));
            // Drop #1 happens on chunk.keys[0] = k, then V::Cycle is stored in
            // chunk.vals[0], then drop #2 panics in tn.mutated() replacing min_key!
            bomb.store(2, AOrd::SeqCst);
            let res = catch_unwind(AssertUnwindSafe(|| {
                m.insert_cow(
                    key(0, &inactive),
                    V::Cycle(slot.clone(), DropToken::new(&live)),
                );
            }));
            assert!(res.is_err());
            // V::Cycle is already in the map; every ancestor along the unwind
            // path must have cleared ACYCLIC.
            assert!(matches!(m.get(&key(0, &inactive)), Some(V::Cycle(_, _))));
            assert!(!m.is_acyclic());
            *slot.lock() = Some(m.clone());
            m.downgrade()
        };

        assert!(live.load(AOrd::SeqCst) > 0);
        trashpit::collect();
        assert_eq!(live.load(AOrd::SeqCst), 0);
        assert!(weak.upgrade().is_none());
    }

    // A value for the randomized test: `Int` cannot reach a lock, `Cycle` can.
    #[derive(Clone)]
    enum RVal {
        Int(i32),
        Cycle(i32, RSlot, #[allow(dead_code)] DropToken),
    }

    type RMap = GcMap<i32, RVal, 4>;
    type RSlot = Gc<GcMutex<Option<RMap>>>;

    impl RVal {
        fn id(&self) -> i32 {
            match self {
                RVal::Int(id) | RVal::Cycle(id, _, _) => *id,
            }
        }
    }

    impl core::fmt::Debug for RVal {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "{}", self.id())
        }
    }

    unsafe impl Trace for RVal {
        const MAY_CYCLE: bool = true;

        fn is_acyclic(&self) -> bool {
            match self {
                RVal::Int(_) => true,
                RVal::Cycle(_, slot, _) => slot.is_acyclic(),
            }
        }

        fn trace(&self, visitor: &mut Visitor<'_>) -> TraceResult {
            match self {
                RVal::Int(_) => Ok(()),
                RVal::Cycle(_, slot, _) => slot.trace(visitor),
            }
        }
    }

    // Random operations over a few maps that share structure, with one value in
    // eight able to reach a lock. After every step each touched map must match
    // its model and pass `invariant`, which checks that no chunk or node is
    // flagged acyclic while it reaches such a value. At the end every map is
    // stored in a slot its values point at, so a flag that hid one of those
    // values from the collector shows up as a leak.
    //
    // A failure prints its seed; rerun it with CHUNKMAP_GC_SEED=<seed>.
    #[test]
    fn gc_random_ops_keep_acyclic_flags_truthful_and_leak_nothing() {
        use alloc::collections::{BTreeMap, BTreeSet};
        use rand::{rngs::StdRng, Rng, SeedableRng};

        const MAPS: usize = 4;
        const KEYS: i32 = 160;

        fn rval(
            rng: &mut StdRng,
            next_id: &mut i32,
            slots: &[RSlot],
            live: &StdArc<AtomicUsize>,
        ) -> RVal {
            *next_id += 1;
            if rng.gen_ratio(1, 8) {
                let slot = slots[rng.gen_range(0..MAPS)].clone();
                RVal::Cycle(*next_id, slot, DropToken::new(live))
            } else {
                RVal::Int(*next_id)
            }
        }

        fn check(seed: u64, step: usize, m: &RMap, model: &BTreeMap<i32, i32>) {
            m.invariant();
            assert!(
                m.into_iter()
                    .map(|(k, v)| (*k, v.id()))
                    .eq(model.iter().map(|(k, v)| (*k, *v))),
                "seed {} step {}: map and model differ",
                seed,
                step
            );
        }

        let fixed = std::env::var("CHUNKMAP_GC_SEED")
            .ok()
            .and_then(|s| s.parse::<u64>().ok());
        let (rounds, steps) = if cfg!(miri) { (1, 200) } else { (8, 4000) };
        for _ in 0..if fixed.is_some() { 1 } else { rounds } {
            let seed = fixed.unwrap_or_else(|| rand::thread_rng().gen());
            std::eprintln!("gc random ops: seed {}", seed);
            let mut rng = StdRng::seed_from_u64(seed);
            let live = StdArc::new(AtomicUsize::new(0));
            let slots: Vec<RSlot> =
                (0..MAPS).map(|_| Gc::new(GcMutex::new(None))).collect();
            let mut maps: Vec<RMap> = (0..MAPS).map(|_| RMap::new()).collect();
            let mut models: Vec<BTreeMap<i32, i32>> = vec![BTreeMap::new(); MAPS];
            let mut next_id = 0;

            for step in 0..steps {
                let a = rng.gen_range(0..MAPS);
                let b = rng.gen_range(0..MAPS);
                let k = rng.gen_range(0..KEYS);
                match rng.gen_range(0..20) {
                    0 => {
                        let v = rval(&mut rng, &mut next_id, &slots, &live);
                        let prev = models[a].insert(k, v.id());
                        let (m, old) = maps[a].insert(k, v);
                        assert_eq!(old.map(|v| v.id()), prev);
                        maps[a] = m;
                    }
                    1 | 2 => {
                        let v = rval(&mut rng, &mut next_id, &slots, &live);
                        let prev = models[a].insert(k, v.id());
                        assert_eq!(maps[a].insert_cow(k, v).map(|v| v.id()), prev);
                    }
                    3 => {
                        let prev = models[a].remove(&k);
                        let (m, old) = maps[a].remove(&k);
                        assert_eq!(old.map(|v| v.id()), prev);
                        maps[a] = m;
                    }
                    4 | 5 => {
                        let prev = models[a].remove(&k);
                        assert_eq!(maps[a].remove_cow(&k).map(|v| v.id()), prev);
                    }
                    6 | 7 => {
                        let v = rval(&mut rng, &mut next_id, &slots, &live);
                        let delete = rng.gen_ratio(1, 3);
                        if delete {
                            models[a].remove(&k);
                        } else {
                            models[a].insert(k, v.id());
                        }
                        let mut f = |k, v, _: Option<(&i32, &RVal)>| {
                            if delete {
                                None
                            } else {
                                Some((k, v))
                            }
                        };
                        if rng.gen() {
                            maps[a].update_cow(k, v, &mut f);
                        } else {
                            maps[a] = maps[a].update(k, v, &mut f).0;
                        }
                    }
                    8 => {
                        let keys: BTreeSet<i32> = (0..rng.gen_range(1..40))
                            .map(|_| rng.gen_range(0..KEYS))
                            .collect();
                        let kvs: Vec<(i32, RVal)> = keys
                            .into_iter()
                            .map(|k| (k, rval(&mut rng, &mut next_id, &slots, &live)))
                            .collect();
                        for (k, v) in &kvs {
                            models[a].insert(*k, v.id());
                        }
                        maps[a] = maps[a].insert_many(kvs);
                    }
                    9 => {
                        let keys: BTreeSet<i32> = (0..rng.gen_range(1..40))
                            .map(|_| rng.gen_range(0..KEYS))
                            .collect();
                        for k in &keys {
                            models[a].remove(k);
                        }
                        maps[a] = maps[a].remove_many(keys);
                    }
                    10 => {
                        let m = maps[a].union(&maps[b], |_, v0, _| Some(v0.clone()));
                        let mut model = models[b].clone();
                        model.extend(models[a].iter().map(|(k, v)| (*k, *v)));
                        maps[a] = m;
                        models[a] = model;
                    }
                    11 => {
                        let m = maps[a].intersect(&maps[b], |_, v0, _| Some(v0.clone()));
                        let model = models[a]
                            .iter()
                            .filter(|(k, _)| models[b].contains_key(k))
                            .map(|(k, v)| (*k, *v))
                            .collect();
                        maps[a] = m;
                        models[a] = model;
                    }
                    12 => {
                        let m = maps[a].diff(&maps[b], |_, _, _| None);
                        let model = models[a]
                            .iter()
                            .filter(|(k, _)| !models[b].contains_key(k))
                            .map(|(k, v)| (*k, *v))
                            .collect();
                        maps[a] = m;
                        models[a] = model;
                    }
                    13 => {
                        let v = rval(&mut rng, &mut next_id, &slots, &live);
                        match maps[a].get_mut_cow(&k) {
                            None => assert!(!models[a].contains_key(&k)),
                            Some(cur) => {
                                models[a].insert(k, v.id());
                                *cur = v;
                            }
                        }
                    }
                    14 => {
                        let v = rval(&mut rng, &mut next_id, &slots, &live);
                        let id = *models[a].entry(k).or_insert(v.id());
                        assert_eq!(maps[a].get_or_insert_cow(k, || v).id(), id);
                    }
                    15 => {
                        let hi = k + rng.gen_range(0..40);
                        for (k, cur) in maps[a].range_mut_cow(k..hi) {
                            if rng.gen_ratio(1, 3) {
                                let v = rval(&mut rng, &mut next_id, &slots, &live);
                                models[a].insert(*k, v.id());
                                *cur = v;
                            }
                        }
                    }
                    16 | 17 => {
                        maps[b] = maps[a].clone();
                        models[b] = models[a].clone();
                    }
                    18 => {
                        maps[a].refresh_acyclic();
                    }
                    _ => {
                        if rng.gen() {
                            let root = maps[a].root().map(|r| r.keep());
                            maps[b] = RMap::from_root(root);
                            models[b] = models[a].clone();
                        } else {
                            trashpit::collect();
                        }
                    }
                }
                check(seed, step, &maps[a], &models[a]);
                check(seed, step, &maps[b], &models[b]);
            }

            for (slot, m) in slots.iter().zip(&maps) {
                *slot.lock() = Some(m.clone());
            }
            drop((maps, slots));
            trashpit::collect();
            assert_eq!(live.load(AOrd::SeqCst), 0, "seed {}: leaked", seed);
        }
    }
}
