//! A fraction with hand-written `Eq`, `Ord` and `Hash`: 1/2 == 2/4, so `HashMap` and `sort` rely on
//! the three agreeing. `#[gentzen::laws]` checks that they do.

use std::{
    cmp::Ordering,
    hash::{Hash, Hasher},
    num::NonZeroU8,
};

/// Random pairs are equal ~1 in 3,000 even with `u8` fields: 100k runs give the `hash` law ~30.
#[derive(Clone, Copy, Debug, gentzen::Arbitrary)]
#[gentzen::laws(eq, ord, hash, clone, runs = 100_000)]
struct Fraction {
    num: u8,
    den: NonZeroU8,
}

impl Fraction {
    /// `num * other.den`, the left side of cross-multiplication.
    fn scaled(self, other: Self) -> u16 {
        u16::from(self.num) * u16::from(other.den.get())
    }
}

impl PartialEq for Fraction {
    fn eq(&self, other: &Self) -> bool {
        self.scaled(*other) == other.scaled(*self)
    }
}

impl Eq for Fraction {}

impl Ord for Fraction {
    fn cmp(&self, other: &Self) -> Ordering {
        self.scaled(*other).cmp(&other.scaled(*self))
    }
}

impl PartialOrd for Fraction {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Hash for Fraction {
    /// Hashes the reduced form, so equal fractions hash the same.
    fn hash<H: Hasher>(&self, state: &mut H) {
        let (mut a, mut b) = (self.num, self.den.get());
        while b != 0 {
            (a, b) = (b, a % b);
        }
        (self.num / a, self.den.get() / a).hash(state);
    }
}
