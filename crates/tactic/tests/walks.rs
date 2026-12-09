use gentzen_core::{Spec, Verdict};
use gentzen_tactic::plausible::plausible;

// Random walks over any `u8` amount: a bound that holds, one that breaks, and a witness.
#[test]
fn random_walks_refute_and_reach() {
    let spec = Spec::new(0u16)
        .action_any("add", |n: &mut u16, k: u8| *n += u16::from(k))
        .by(plausible().runs(200).steps(5))
        .theorem("never past 5 × 255", |n| *n <= 5 * 255)
        .theorem("never past 500", |n| *n <= 500)
        .reachable("past 300", |_, _, n| *n > 300);
    let verdicts = spec.verify();
    assert!(
        matches!(verdicts[0].1, Verdict::Sampled { .. }),
        "{verdicts:?}"
    );
    let Verdict::Refuted { trace } = &verdicts[1].1 else {
        panic!("{verdicts:?}")
    };
    assert!(trace.last().is_some_and(|(_, n)| *n > 500), "{trace:?}");
    assert!(
        matches!(verdicts[2].1, Verdict::Reached { .. }),
        "{verdicts:?}"
    );
}
