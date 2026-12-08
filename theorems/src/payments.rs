//! Properties of payments, fees and transfers.

use gentzen::assume;

use crate::{fee, transfer};

/// A transfer moves value between two balances without creating or destroying any.
///
/// Arguments are the ∀ variables. `bv_decide` samples under `cargo test`, Kani proves it.
#[gentzen::theorem(by = bv_decide)]
fn transfer_conserves(from: u64, to: u64, amt: u64) -> bool {
    transfer(from, to, amt).is_none_or(|(f, t)| f as u128 + t as u128 == from as u128 + to as u128)
}

/// Paying and paying back the same amount restores both balances.
///
/// `uses = transfer`: Kani reasons from `transfer`'s proved contract, not its body.
#[gentzen::theorem(by = bv_decide, uses = transfer)]
fn round_trip_restores(alice: u64, bob: u64, amt: u64) -> bool {
    // The contract's precondition, which every call must meet.
    assume(amt <= alice && bob.checked_add(amt).is_some());
    let Some((alice_after, bob_after)) = transfer(alice, bob, amt) else {
        return false;
    };
    transfer(bob_after, alice_after, amt) == Some((bob, alice))
}

/// A fee of at most 100% never exceeds the amount it is charged on.
// Sampled, not proved: Kani times out on the 64-bit division (u128, u64 and kissat all >120s).
#[gentzen::theorem(by = plausible)]
// Only fee rates up to 100% are meaningful.
fn fee_never_exceeds_amount(amount: u64, #[gentzen::range(0..=10_000)] bps: u16) -> bool {
    fee(amount, bps) <= amount
}

/// `plausible` is evidence, not proof, so this stays `sampled`.
#[gentzen::theorem(by = plausible, runs = 5_000, description = "A larger amount never pays a smaller fee.")]
fn fee_is_monotonic(a: u64, b: u64, bps: u16) -> bool {
    // Without the bps bound, plausible finds (2^56, 2^61.3, 64000): the u64 cast wraps.
    assume(a <= b && bps <= 10_000);
    fee(a, bps) <= fee(b, bps)
}

/// 64 byte-sized amounts never sum past 64 × 255.
///
/// Kani proves `total`'s loop through its `#[gentzen::invariant]`, without `unwind`.
#[gentzen::theorem(by = bv_decide)]
fn total_is_bounded(amounts: [u8; 64]) -> bool {
    crate::total(&amounts) <= 64 * 255
}
