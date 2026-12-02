//! The pinocchio vault as plain Rust: three lamport balances. Induction proves its theorems
//! for any amount; `solana::svm::pinocchio_vault` checks that the real program refines it.

use gentzen::{Inductive, inductive};

/// `Rent::default().minimum_balance(0)` plus 10: rent lets a wallet spend only 10 lamports,
/// which keeps the states `decide` must visit few.
pub(crate) const WALLET: u64 = 890_880 + 10;
/// `Rent::default().minimum_balance(32)`: the vault starts with its rent and nothing to withdraw.
pub(crate) const VAULT_RENT: u64 = 1_113_600;

/// alice's and bob's wallets and alice's vault, in lamports.
#[derive(Clone, PartialEq, Eq, Hash, Debug, gentzen::Arbitrary)]
pub(crate) struct Lamports {
    pub(crate) alice: u64,
    pub(crate) bob: u64,
    pub(crate) vault: u64,
}

/// What the vault program can do to the balances: anyone deposits, only alice withdraws.
/// Amounts are `u32`, as in the program theorems' instructions.
#[derive(Clone, Debug, gentzen::Arbitrary)]
pub(crate) enum Transfer {
    AliceDeposits(u32),
    BobDeposits(u32),
    AliceWithdraws(u32),
}

pub(crate) fn transfer(s: &mut Lamports, transfer: Transfer) -> Result<(), &'static str> {
    let (from, to, amount) = match transfer {
        Transfer::AliceDeposits(n) => (&mut s.alice, &mut s.vault, n),
        Transfer::BobDeposits(n) => (&mut s.bob, &mut s.vault, n),
        Transfer::AliceWithdraws(n) => (&mut s.vault, &mut s.alice, n),
    };
    let amount = u64::from(amount);
    let (left, right) = (from.checked_sub(amount), to.checked_add(amount));
    let (Some(left), Some(right)) = (left, right) else {
        return Err("insufficient or overflowing balance");
    };
    (*from, *to) = (left, right);
    Ok(())
}

/// The start of the program theorems: each wallet holds `WALLET`, the vault its rent.
pub(crate) fn start() -> Lamports {
    Lamports {
        alice: WALLET,
        bob: WALLET,
        vault: VAULT_RENT,
    }
}

const TOTAL: u128 = 2 * WALLET as u128 + VAULT_RENT as u128;

/// For any amounts, the vault model never mints or burns lamports and bob never gains.
#[gentzen::theorem(by = induction)]
fn lamport_model() -> Inductive<Lamports, Transfer> {
    inductive(start(), transfer)
        // Summed in u128: theorems see every state, where u64 sums overflow.
        .theorem("lamports conserved", |s| {
            s.alice as u128 + s.bob as u128 + s.vault as u128 == TOTAL
        })
        .theorem("bob never gains", |s| s.bob <= WALLET)
}
