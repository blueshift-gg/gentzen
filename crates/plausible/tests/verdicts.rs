use gentzen_core::FnTactic;
use gentzen_plausible::plausible;

fn transfer(from: u64, to: u64, amt: u64) -> Option<(u64, u64)> {
    let from = from.checked_sub(amt)?;
    let to = to.checked_add(amt)?;
    Some((from, to))
}

// Calls the tactic directly so this expected refutation is not recorded in `cargo gentzen` reports.
#[test]
#[should_panic(expected = "theorem refuted by plausible")]
fn always_succeeds_is_refuted() {
    plausible().check(&|from: u64, to: u64, amt: u64| transfer(from, to, amt).is_some());
}
