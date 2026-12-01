use std::cell::Cell;
use std::marker::PhantomData;
use std::num::NonZeroU64;

use elsa::sync::LockFreeFrozenVec;

#[test]
fn test_lockfree_send_sync() {
    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}

    assert_send::<LockFreeFrozenVec<u64>>();
    assert_sync::<LockFreeFrozenVec<u64>>();
    assert_send::<LockFreeFrozenVec<PhantomData<Cell<()>>>>();
    assert_sync::<LockFreeFrozenVec<PhantomData<Cell<()>>>>();
}

#[test]
fn test_lockfree_clone_push_race() {
    let v = LockFreeFrozenVec::<u64>::new();
    std::thread::scope(|s| {
        s.spawn(|| {
            for i in 0..100u64 {
                v.push(i);
            }
        });
        s.spawn(|| {
            for _ in 0..30 {
                let c = v.clone();
                for i in 0..c.len() {
                    assert_eq!(c.get(i), Some(i as u64));
                }
            }
        });
    });
}

#[test]
fn test_lockfree_clone_partial_buffers_non_zero_and_bool() {
    for count in [1usize, 3, 4, 15, 16] {
        let v_bool = LockFreeFrozenVec::new();
        let v_nz = LockFreeFrozenVec::new();
        for i in 0..count {
            v_bool.push(i % 2 == 0);
            v_nz.push(NonZeroU64::new((i + 1) as u64).unwrap());
        }
        let cloned_bool = v_bool.clone();
        let cloned_nz = v_nz.clone();
        assert_eq!(cloned_bool.len(), count);
        assert_eq!(cloned_nz.len(), count);
        for i in 0..count {
            assert_eq!(cloned_bool.get(i), Some(i % 2 == 0));
            assert_eq!(
                cloned_nz.get(i),
                Some(NonZeroU64::new((i + 1) as u64).unwrap())
            );
        }
        cloned_bool.push(true);
        cloned_nz.push(NonZeroU64::new(999).unwrap());
        assert_eq!(cloned_bool.get(count), Some(true));
        assert_eq!(cloned_nz.get(count), Some(NonZeroU64::new(999).unwrap()));
    }
}
