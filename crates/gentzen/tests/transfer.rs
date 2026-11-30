use gentzen::{assume, bv_decide, forall, plausible};

fn transfer(from: u64, to: u64, amt: u64) -> Option<(u64, u64)> {
    let from = from.checked_sub(amt)?;
    let to = to.checked_add(amt)?;
    Some((from, to))
}

fn transfer_conserves(from: u64, to: u64, amt: u64) -> bool {
    assume(amt <= from);
    transfer(from, to, amt).is_none_or(|(f, t)| f as u128 + t as u128 == from as u128 + to as u128)
}

#[test]
#[cfg_attr(kani, kani::proof)]
fn conservation_holds() {
    forall(transfer_conserves).by(bv_decide());
}

#[test]
#[should_panic(expected = "theorem refuted by plausible")]
fn always_succeeds_is_refuted() {
    forall(|from: u64, to: u64, amt: u64| transfer(from, to, amt).is_some()).by(plausible());
}
