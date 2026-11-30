use std::ops::Deref;

use elsa::FrozenVec;
use stable_deref_trait::StableDeref;

struct Yo<'a> {
    some_flag: bool,
    reference: &'a FrozenVec<Box<Yo<'a>>>,
}
impl Clone for Yo<'_> {
    fn clone(&self) -> Self {
        self.reference.push(Box::new(Yo {
            some_flag: self.some_flag,
            reference: &self.reference,
        }));

        Self {
            some_flag: self.some_flag,
            reference: self.reference,
        }
    }
}

#[test]
#[should_panic]
fn test_miri() {
    let vec: FrozenVec<Box<Yo>> = FrozenVec::new();

    let something = Box::new(Yo {
        some_flag: true,
        reference: &vec,
    });

    vec.push(something);
    let _ = vec.clone();
}

#[test]
#[should_panic]
fn test_miri_reallocate_unboxed() {
    struct UnboxedYo<'a> {
        some_flag: bool,
        reference: &'a FrozenVec<UnboxedYo<'a>>,
    }
    impl Clone for UnboxedYo<'_> {
        fn clone(&self) -> Self {
            self.reference.push(UnboxedYo {
                some_flag: self.some_flag,
                reference: self.reference,
            });
            Self {
                some_flag: self.some_flag,
                reference: self.reference,
            }
        }
    }

    let vec: FrozenVec<UnboxedYo> = FrozenVec::from(Vec::with_capacity(1));
    vec.push(UnboxedYo {
        some_flag: true,
        reference: &vec,
    });
    let _ = vec.clone();
}

#[test]
#[should_panic]
fn test_miri_reallocate_boxed() {
    let vec: FrozenVec<Box<Yo>> = FrozenVec::from(Vec::with_capacity(1));
    vec.push(Box::new(Yo {
        some_flag: true,
        reference: &vec,
    }));
    let _ = vec.clone();
}

#[test]
fn test_reentrant_read_during_clone() {
    struct ReadOnClone<'a> {
        val: usize,
        reference: &'a FrozenVec<Box<ReadOnClone<'a>>>,
    }
    impl Clone for ReadOnClone<'_> {
        fn clone(&self) -> Self {
            assert_eq!(self.reference.len(), 1);
            assert_eq!(self.reference.get(0).unwrap().val, self.val);
            Self {
                val: self.val,
                reference: self.reference,
            }
        }
    }

    let vec: FrozenVec<Box<ReadOnClone>> = FrozenVec::new();
    vec.push(Box::new(ReadOnClone {
        val: 42,
        reference: &vec,
    }));
    let cloned = vec.clone();
    assert_eq!(cloned.len(), 1);
    assert_eq!(cloned.get(0).unwrap().val, 42);
}

#[test]
#[should_panic]
fn test_reentrant_deref_push_get() {
    struct Evil<'a>(Option<&'a FrozenVec<Evil<'a>>>);
    impl Deref for Evil<'_> {
        type Target = str;
        fn deref(&self) -> &str {
            if let Some(vec) = self.0 {
                for _ in 0..4 {
                    vec.push_get(Evil(None));
                }
            }
            "stable"
        }
    }
    unsafe impl StableDeref for Evil<'_> {}

    let vec = FrozenVec::new();
    vec.push_get(Evil(Some(&vec)));
}
