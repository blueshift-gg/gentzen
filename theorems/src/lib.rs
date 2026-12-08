//! Small programs below, and `#[gentzen::theorem]`s about them: payments, a vault, classic
//! concurrency and distributed protocols, and `solana`; run `cargo gentzen`.
//! Regression tests of each tactic's own verdicts live in that tactic's crate.

// Kani's loop invariants (`#[gentzen::invariant]` in `total`) are attributes on loops.
#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]

// Kani cannot build the thread scheduler; these are not Kani proofs.
#[cfg(all(test, not(kani)))]
mod counter;
#[cfg(test)]
mod codec;
#[cfg(test)]
mod dining_philosophers;
#[cfg(test)]
mod fraction;
#[cfg(test)]
mod lamports;
#[cfg(test)]
mod payments;
#[cfg(test)]
mod peterson;
#[cfg(test)]
mod token_bucket;
#[cfg(test)]
mod two_phase_commit;
#[cfg(test)]
mod vault;
// Kani cannot build the SVM, and none of these is a `bv_decide` theorem.
#[cfg(all(test, not(kani)))]
mod solana;

#[cfg(test)]
mod crypto;

/// Moves `amt` from one balance to another, failing instead of overflowing.
// Total: no `requires`, since Kani checks it at every call. `ensures` covers both outcomes.
#[gentzen_macros::contract(ensures(|result| match result {
    Some((f, t)) => *f == from - amt && *t == to + amt,
    None => amt > from || to.checked_add(amt).is_none(),
}))]
pub fn transfer(from: u64, to: u64, amt: u64) -> Option<(u64, u64)> {
    let from = from.checked_sub(amt)?;
    let to = to.checked_add(amt)?;
    Some((from, to))
}

/// Sum of `amounts`; the invariant lets Kani prove the loop for any length, not by unrolling it.
#[gentzen_macros::invariants]
pub fn total(amounts: &[u8]) -> u32 {
    let (mut i, mut sum) = (0, 0u32);
    #[gentzen::invariant(i <= amounts.len() && sum <= 255 * i as u32)]
    while i < amounts.len() {
        sum += u32::from(amounts[i]);
        i += 1;
    }
    sum
}

/// Fee of `bps` basis points on `amount`, rounded down.
pub fn fee(amount: u64, bps: u16) -> u64 {
    (amount as u128 * bps as u128 / 10_000) as u64
}

/// A vault that caps total deposits at 20 and never pays out more than it holds.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
#[cfg_attr(test, derive(gentzen::Arbitrary))]
pub struct Vault {
    pub balance: u8,
    pub deposited: u8,
}

impl Vault {
    pub fn deposit(&mut self, n: u8) -> Result<(), &'static str> {
        if self.deposited.checked_add(n).is_none_or(|total| total > 20) {
            return Err("deposit cap reached");
        }
        self.balance += n;
        self.deposited += n;
        Ok(())
    }

    pub fn withdraw(&mut self, n: u8) -> Result<(), &'static str> {
        if n > self.balance {
            return Err("insufficient balance");
        }
        self.balance -= n;
        Ok(())
    }
}
