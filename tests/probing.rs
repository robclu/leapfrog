use leapfrog::{HashMap, LeapMap};
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
struct CollidingHasher(u64);

impl Hasher for CollidingHasher {
    fn finish(&self) -> u64 {
        // Force distinct keys into 4 colliding hash values with realistic high bits
        // while staying non-zero (null_hash is 0).
        0x10_0000 | ((self.0 & 0x3) << 2) | 1
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = self.0.wrapping_mul(31).wrapping_add(b as u64);
        }
    }
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash, Default)]
struct WideKey([u64; 4]);

#[test]
fn hashmap_probe_chains_and_hash_collisions() {
    let mut map =
        HashMap::<u64, u64, BuildHasherDefault<CollidingHasher>>::with_capacity_and_hasher(
            64,
            BuildHasherDefault::default(),
        );

    for k in 1..=32u64 {
        assert_eq!(map.insert(k, k * 10), None);
    }

    for k in 1..=32u64 {
        assert_eq!(map.get(&k), Some(&(k * 10)));
        assert_eq!(map.get_key_value(&k), Some((&k, &(k * 10))));
        let val = map.get_mut(&k).expect("key must exist");
        *val += 1;
        assert_eq!(map.get(&k), Some(&(k * 10 + 1)));
    }

    for miss in 100..=132u64 {
        assert_eq!(map.get(&miss), None);
        assert_eq!(map.get_mut(&miss), None);
    }

    for k in (1..=32u64).step_by(2) {
        assert_eq!(map.remove(&k), Some(k * 10 + 1));
        assert_eq!(map.get(&k), None);
        assert_eq!(map.get_mut(&k), None);
    }

    for k in (2..=32u64).step_by(2) {
        assert_eq!(map.get(&k), Some(&(k * 10 + 1)));
    }
}

#[test]
fn leapmap_u64_probe_chains_collisions_and_resize() {
    let map = LeapMap::<u64, u64, BuildHasherDefault<CollidingHasher>>::with_capacity_and_hasher(
        16,
        BuildHasherDefault::default(),
    );

    for k in 1..=48u64 {
        assert_eq!(map.insert(k, k * 10), None);
    }

    for k in 1..=48u64 {
        let mut r = map.get(&k).expect("key must exist");
        assert_eq!(r.value(), Some(k * 10));
        assert_eq!(map.update(&k, k * 10 + 5), Some(k * 10));
        assert_eq!(map.try_insert(k, 999), Some(k * 10 + 5));
    }

    for miss in 100..=148u64 {
        assert!(map.get(&miss).is_none());
        assert_eq!(map.remove(&miss), None);
    }

    for k in (1..=48u64).step_by(2) {
        assert_eq!(map.remove(&k), Some(k * 10 + 5));
        assert!(map.get(&k).is_none());
    }

    for k in (2..=48u64).step_by(2) {
        assert_eq!(map.get(&k).and_then(|mut r| r.value()), Some(k * 10 + 5));
    }
}

#[test]
fn leapmap_non_lock_free_key_probe_chains_and_remove() {
    let map =
        LeapMap::<WideKey, u64, BuildHasherDefault<CollidingHasher>>::with_capacity_and_hasher(
            16,
            BuildHasherDefault::default(),
        );

    let make_key = |k: u64| WideKey([k, k.wrapping_mul(3), k ^ 0x55aa, k + 7]);

    for k in 1..=40u64 {
        let key = make_key(k);
        assert_eq!(map.insert(key, k * 100), None);
    }

    for k in 1..=40u64 {
        let key = make_key(k);
        assert_eq!(map.get(&key).and_then(|mut r| r.value()), Some(k * 100));
        assert_eq!(map.insert(key, k * 100 + 1), Some(k * 100));
    }

    for miss in 100..=140u64 {
        let key = make_key(miss);
        assert!(map.get(&key).is_none());
        assert_eq!(map.remove(&key), None);
    }

    for k in 1..=40u64 {
        let key = make_key(k);
        assert_eq!(map.remove(&key), Some(k * 100 + 1));
        assert!(map.get(&key).is_none());
    }
}
