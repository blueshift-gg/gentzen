//! `exhaust` is a proof, so it must find a lone counterexample that sampling would likely miss.

#[test]
#[should_panic(expected = "theorem refuted at (12288,)")]
fn finds_the_only_counterexample() {
    gentzen_core::forall(|a: u16| a != 12_288).exhaust((0..=u16::MAX).map(|a| (a,)));
}
