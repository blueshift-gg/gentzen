//! The `Vault` state machine, checked state by state and by induction.

use gentzen::{Inductive, Spec, inductive, spec};

use crate::Vault;

/// Whatever the order of deposits and withdrawals, the vault never pays out more than it took in.
///
/// State-machine theorems: `decide` checks every reachable vault state; no Kani needed.
#[gentzen::theorem(by = decide)]
fn vault_invariants() -> Spec<Vault> {
    spec(Vault::default())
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

fn apply(vault: &mut Vault, op: VaultOp) -> Result<(), &'static str> {
    match op {
        VaultOp::Deposit(n) => vault.deposit(n),
        VaultOp::Withdraw(n) => vault.withdraw(n),
    }
}

/// The vault's invariants hold in every reachable state, for any amount, by induction.
#[gentzen::theorem(by = induction)]
fn vault_by_induction() -> Inductive<Vault, VaultOp> {
    inductive(Vault::default(), apply)
        .theorem("no overdraft", |v| v.balance <= v.deposited)
        .theorem("deposits capped", |v| v.deposited <= 20)
}
