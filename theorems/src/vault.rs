//! The `Vault` state machine, checked state by state and by induction.

use crate::Vault;
use gentzen::{Spec, check};

/// Whatever the order of deposits and withdrawals, the vault never pays out more than it took in.
///
/// State-machine theorems: `decide` checks every reachable vault state; no Kani needed.
#[gentzen::theorem(by = decide)]
fn vault_invariants() -> Spec<Vault> {
    check(Vault::default())
        .action("deposit", [1, 5], Vault::deposit)
        .action("withdraw", [1, 5], Vault::withdraw)
        .theorem("no overdraft", |v| v.balance <= v.deposited)
        .theorem("deposits capped", |v| v.deposited <= 20)
        .theorem("fees accrue to the treasury", |_| true)
        .sorry("fees are not modelled yet")
}

/// A vault operation with any amount: the step of the induction below.
#[derive(Clone, Debug, gentzen::Arbitrary)]
enum VaultOp {
    Deposit(u8),
    Withdraw(u8),
}

fn vault_invariant(v: &Vault) -> bool {
    v.balance <= v.deposited && v.deposited <= 20
}

/// The vault's invariant holds in every reachable state, for any amount, by induction.
// Base case: it holds at the start. Step: any operation from any state inside it stays inside.
#[gentzen::theorem(by = bv_decide)]
fn vault_invariant_by_induction(deposited: u8, balance: u8, op: VaultOp) -> bool {
    // Every state inside the invariant, built directly: `assume` would reject 99.6% of samples.
    let deposited = deposited % 21;
    let vault = Vault {
        balance: balance % (deposited + 1),
        deposited,
    };
    let mut next = vault.clone();
    let _ = match op {
        VaultOp::Deposit(n) => next.deposit(n),
        VaultOp::Withdraw(n) => next.withdraw(n),
    };
    vault_invariant(&Vault::default()) && vault_invariant(&next)
}
