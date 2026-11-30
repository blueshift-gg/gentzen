//! Each test is one theorem; `cargo gentzen` reports how strongly each one is established.

use gentzen::{assume, bv_decide, check, decide, forall, plausible};
use crate::{Vault, fee, transfer};

/// `#[gentzen::theorem]` = `#[test]` + Kani proof: sampled by `cargo test`, proved by `cargo gentzen`.
#[gentzen::theorem]
fn transfer_conserves() {
    forall(|from: u64, to: u64, amt: u64| {
        transfer(from, to, amt).is_none_or(|(f, t)| f as u128 + t as u128 == from as u128 + to as u128)
    })
    .by(bv_decide());
}

/// Precondition with `assume`: only fee rates up to 100% are meaningful.
/// Sampled, not proved: Kani times out on the 64-bit division (u128, u64 and kissat all >120s).
#[test]
fn fee_never_exceeds_amount() {
    forall(|amount: u64, bps: u16| {
        assume(bps <= 10_000);
        fee(amount, bps) <= amount
    })
    .by(plausible());
}

/// Plain `#[test]` never goes to Kani, so this stays `sampled`: evidence, not proof.
#[test]
fn fee_is_monotonic() {
    forall(|a: u64, b: u64, bps: u16| {
        // Without the bps bound, plausible finds (2^56, 2^61.3, 64000): the u64 cast wraps.
        assume(a <= b && bps <= 10_000);
        fee(a, bps) <= fee(b, bps)
    })
    .by(plausible().runs(5_000));
}

/// State-machine theorems: `decide` checks every reachable vault state; no Kani needed.
#[test]
fn vault_invariants() {
    check(Vault::default())
        .action("deposit", [1, 5], Vault::deposit)
        .action("withdraw", [1, 5], Vault::withdraw)
        .theorem("no overdraft", |v| v.balance <= v.deposited)
        .theorem("deposits capped", |v| v.deposited <= 20)
        .by(decide().depth(4))
        .theorem("fees accrue to the treasury", |_| true)
        .sorry("fees are not modelled yet")
        .run();
}
