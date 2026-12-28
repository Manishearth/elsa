use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, HashMap};
use std::hash::BuildHasherDefault;

type Hasher = BuildHasherDefault<DefaultHasher>;

#[test]
fn map_with_custom_hasher() {
    let map = elsa::FrozenMap::from(HashMap::<i32, Box<i32>, Hasher>::default());
    assert!(map.is_empty());
    map.insert(1, Box::new(10));
    assert_eq!(map.len(), 1);
    assert!(map.capacity() >= 1);
}

#[test]
fn btree_map_with_key_that_is_not_hash() {
    #[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
    struct Key(i32);

    let one = || elsa::FrozenBTreeMap::from(BTreeMap::from([(Key(1), Box::new(10))]));
    let two = one();
    two.insert(Key(2), Box::new(20));
    assert_eq!(two.len(), 2);
    assert!(one() == one());
    assert!(one() != two);
}

#[test]
fn vec_capacity_without_stable_deref() {
    let vec = elsa::FrozenVec::<u32>::new();
    vec.reserve(8);
    assert!(vec.capacity() >= 8);

    let vec = elsa::sync::FrozenVec::from(Vec::<u32>::with_capacity(8));
    assert!(vec.capacity() >= 8);
}

#[test]
fn sync_map_capacity() {
    let map = elsa::sync::FrozenMap::new();
    map.insert(1, Box::new(10));
    assert!(map.capacity() >= 1);
}

#[cfg(feature = "indexmap")]
#[test]
fn index_collections() {
    let map = elsa::FrozenIndexMap::new();
    assert_eq!(map.len(), 0);
    map.insert("a", Box::new(1));
    map.insert("a", Box::new(2));
    assert_eq!(map.len(), 1);
    assert!(map.capacity() >= 1);

    let set = elsa::FrozenIndexSet::new();
    assert!(set.is_empty());
    set.insert(Box::new("a"));
    set.insert(Box::new("a"));
    assert!(!set.is_empty());
    assert_eq!(set.len(), 1);
    assert!(set.capacity() >= 1);
}
