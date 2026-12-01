use std::cmp::PartialEq;
use std::ptr;

use elsa::FrozenVec;

#[derive(Clone)]
struct Yo<'a> {
    some_flag: bool,
    reference: &'a FrozenVec<Box<Yo<'a>>>,
}

impl PartialEq for Yo<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.reference.push(Box::new(Yo {
            some_flag: self.some_flag,
            reference: self.reference,
        }));
        ptr::eq(self.reference, other.reference) && self.some_flag == other.some_flag
    }
}

#[test]
#[should_panic]
fn test_miri() {
    let vec: FrozenVec<Box<Yo>> = FrozenVec::new();
    let other_vec = FrozenVec::new();
    let something = Box::new(Yo {
        some_flag: true,
        reference: &vec,
    });
    other_vec.push(something.clone());
    vec.push(something);
    let _ = vec == other_vec;
}

#[test]
#[should_panic]
fn test_miri_reallocate_boxed_self() {
    let vec: FrozenVec<Box<Yo>> = FrozenVec::from(Vec::with_capacity(1));
    let other_vec: FrozenVec<Box<Yo>> = FrozenVec::from(Vec::with_capacity(1));
    let something = Box::new(Yo {
        some_flag: true,
        reference: &vec,
    });
    other_vec.push(something.clone());
    vec.push(something);
    let _ = vec == other_vec;
}

#[test]
#[should_panic]
fn test_miri_reallocate_boxed_other() {
    let vec: FrozenVec<Box<Yo>> = FrozenVec::from(Vec::with_capacity(1));
    let other_vec: FrozenVec<Box<Yo>> = FrozenVec::from(Vec::with_capacity(1));
    let something = Box::new(Yo {
        some_flag: true,
        reference: &other_vec,
    });
    other_vec.push(something.clone());
    vec.push(something);
    let _ = vec == other_vec;
}

#[test]
fn test_self_equality_and_reentrant_read() {
    struct ReadOnEq<'a> {
        val: usize,
        reference: &'a FrozenVec<Box<ReadOnEq<'a>>>,
    }
    impl PartialEq for ReadOnEq<'_> {
        fn eq(&self, other: &Self) -> bool {
            assert_eq!(self.reference.len(), 1);
            assert_eq!(self.reference.get(0).unwrap().val, self.val);
            self.val == other.val
        }
    }

    let vec: FrozenVec<Box<ReadOnEq>> = FrozenVec::new();
    vec.push(Box::new(ReadOnEq {
        val: 7,
        reference: &vec,
    }));
    assert!(vec == vec);
}
