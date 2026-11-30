//! End-to-end tests of gentzen: small programs below, theorems about them in `theorems`,
//! and regression tests of each tactic's verdicts in `decide` and `plausible`.

#[cfg(test)]
mod decide;
#[cfg(test)]
mod plausible;
#[cfg(test)]
mod theorems;

/// Moves `amt` from one balance to another, failing instead of overflowing.
pub fn transfer(from: u64, to: u64, amt: u64) -> Option<(u64, u64)> {
    let from = from.checked_sub(amt)?;
    let to = to.checked_add(amt)?;
    Some((from, to))
}

/// Fee of `bps` basis points on `amount`, rounded down.
pub fn fee(amount: u64, bps: u16) -> u64 {
    (amount as u128 * bps as u128 / 10_000) as u64
}

/// A vault that caps total deposits at 20 and never pays out more than it holds.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Vault {
    pub balance: u8,
    pub deposited: u8,
}

impl Vault {
    pub fn deposit(&mut self, n: u8) -> Result<(), &'static str> {
        if self.deposited + n > 20 {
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
