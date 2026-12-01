//! Each `#[gentzen::theorem]` is one formal check; `cargo gentzen` reports how strongly it holds.
//! The first paragraph of a theorem's doc comment is its description in the report.

use crate::{Vault, fee, transfer};
use gentzen::{Spec, assume, check};

/// A transfer moves value between two balances without creating or destroying any.
///
/// Arguments are the ∀ variables. `bv_decide` samples under `cargo test`, Kani proves it.
#[gentzen::theorem(by = bv_decide)]
fn transfer_conserves(from: u64, to: u64, amt: u64) -> bool {
    transfer(from, to, amt).is_none_or(|(f, t)| f as u128 + t as u128 == from as u128 + to as u128)
}

/// A fee of at most 100% never exceeds the amount it is charged on.
// Sampled, not proved: Kani times out on the 64-bit division (u128, u64 and kissat all >120s).
#[gentzen::theorem(by = plausible)]
fn fee_never_exceeds_amount(amount: u64, bps: u16) -> bool {
    // Only fee rates up to 100% are meaningful.
    assume(bps <= 10_000);
    fee(amount, bps) <= amount
}

/// `plausible` is evidence, not proof, so this stays `sampled`.
#[gentzen::theorem(by = plausible, runs = 5_000, description = "A larger amount never pays a smaller fee.")]
fn fee_is_monotonic(a: u64, b: u64, bps: u16) -> bool {
    // Without the bps bound, plausible finds (2^56, 2^61.3, 64000): the u64 cast wraps.
    assume(a <= b && bps <= 10_000);
    fee(a, bps) <= fee(b, bps)
}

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
