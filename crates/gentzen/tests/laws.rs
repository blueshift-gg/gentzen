use std::{
    cmp::Ordering,
    hash::{Hash, Hasher},
};

use gentzen::laws;

/// Equal on `id` alone, but hashes and orders by `note` too: breaks every law but `clone`.
#[derive(Clone, Debug)]
struct Order {
    id: u8,
    note: u8,
}

impl PartialEq for Order {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for Order {}
impl Hash for Order {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.id, self.note).hash(state);
    }
}
impl Ord for Order {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.id, self.note).cmp(&(other.id, other.note))
    }
}
impl PartialOrd for Order {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Never equal to anything, itself included.
#[derive(Debug)]
struct Nan;
impl PartialEq for Nan {
    fn eq(&self, _: &Self) -> bool {
        false
    }
}
impl Eq for Nan {}
impl Clone for Nan {
    fn clone(&self) -> Self {
        Nan
    }
}

#[test]
fn laws_catch_broken_impls() {
    let order = |id, note| Order { id, note };
    assert!(!laws::hash(order(1, 1), order(1, 2)));
    assert!(!laws::ord(order(1, 1), order(1, 2), order(0, 0)));
    assert!(!laws::eq(Nan, Nan, Nan));
    assert!(!laws::clone(Nan));
    // A sound impl passes: std's derives on a tuple.
    assert!(laws::eq((1, 2), (1, 2), (1, 2)) && laws::ord((1, 2), (1, 3), (2, 0)));
    assert!(laws::hash((1, 2), (1, 2)) && laws::clone((1, 2)));
}
