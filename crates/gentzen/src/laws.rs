//! Laws that std's maps, sets and sorts assume of `Eq`, `Ord`, `Hash` and `Clone` impls but never
//! check. Each returns whether it holds; `#[gentzen::laws(..)]` makes each one a theorem.

use std::{
    cmp::Ordering,
    hash::{BuildHasher, BuildHasherDefault, DefaultHasher, Hash},
};

/// `==` is an equivalence: reflexive, symmetric and transitive; `!=` is its negation.
#[allow(clippy::eq_op)] // `a == a` is the law, not a typo.
pub fn eq<T: Eq>(a: T, b: T, c: T) -> bool {
    let equivalence = a == a && (a == b) == (b == a) && (!(a == b && b == c) || a == c);
    equivalence && (a != b) != a.eq(&b)
}

/// `cmp` is a total order, and `partial_cmp`, `<`, `<=`, `>`, `>=` and `==` agree with it.
pub fn ord<T: Ord>(a: T, b: T, c: T) -> bool {
    let ab = a.cmp(&b);
    let order = a.cmp(&a) == Ordering::Equal
        && ab == b.cmp(&a).reverse()
        && (!(ab.is_le() && b.cmp(&c).is_le()) || a.cmp(&c).is_le());
    let operators = (a < b) == ab.is_lt()
        && (a <= b) == ab.is_le()
        && (a > b) == ab.is_gt()
        && (a >= b) == ab.is_ge();
    order && operators && a.partial_cmp(&b) == Some(ab) && ab.is_eq() == (a == b)
}

/// Values that are `==` hash the same, as `HashMap` lookups need. Checked with `DefaultHasher`
/// only; a `Hash` that feeds other hashers different data is not caught.
pub fn hash<T: Eq + Hash>(a: T, b: T) -> bool {
    let hash_of = |x: &T| BuildHasherDefault::<DefaultHasher>::default().hash_one(x);
    // `eq`, not `!=`: an impl may override `ne` too.
    !a.eq(&b) || hash_of(&a) == hash_of(&b)
}

/// A clone is `==` to the original.
pub fn clone<T: Clone + Eq>(a: T) -> bool {
    a.clone() == a
}
