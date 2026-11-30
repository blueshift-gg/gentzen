//! Prints verdicts and, when `cargo gentzen` sets `GENTZEN_REPORT`, records them for its report.

use std::fmt::Debug;
use std::fs::OpenOptions;
use std::io::Write;
use std::path::Path;

use crate::Verdict;

/// The running test's name, which libtest gives its thread; it matches the Kani harness name.
pub(crate) fn test_name() -> Option<String> {
    std::thread::current().name().filter(|name| *name != "main").map(str::to_owned)
}

/// Appends `status \t name \t detail` to `$GENTZEN_REPORT/verdicts.tsv`.
pub(crate) fn record(status: &str, name: &str, detail: &str) {
    let Some(dir) = std::env::var_os("GENTZEN_REPORT") else { return };
    let clean = |s: &str| s.replace(['\t', '\n'], " ");
    let line = format!("{status}\t{}\t{}\n", clean(name), clean(detail));
    // A single append-mode write per line keeps parallel test threads from interleaving.
    let path = Path::new(&dir).join("verdicts.tsv");
    let written = OpenOptions::new().create(true).append(true).open(&path).and_then(|mut f| f.write_all(line.as_bytes()));
    if let Err(err) = written {
        eprintln!("gentzen: cannot record verdict in {}: {err}", path.display());
    }
}

impl<S: Debug> Verdict<S> {
    /// Prints and records this verdict; returns the failure message if it fails the theorem.
    pub(crate) fn report(&self, name: &str, tactic: &str) -> Option<String> {
        let (symbol, status, detail) = match self {
            Verdict::Proved { states } => ("✓", "proved", format!("{tactic}: all {states} cases")),
            Verdict::Bounded { states, depth } => ("~", "bounded", format!("{tactic}: {states} states, depth ≤ {depth}")),
            Verdict::Sampled { runs } => ("~", "sampled", format!("{tactic}: {runs} runs")),
            Verdict::Sorry { reason } => ("?", "sorry", reason.clone()),
            Verdict::Inconclusive { states } => (
                "✗",
                "inconclusive",
                format!("{tactic}: gave up after {states} states; raise the budget or accept a bound with `.depth(n)`"),
            ),
            Verdict::Refuted { trace } => {
                let steps: Vec<_> = trace
                    .iter()
                    .enumerate()
                    .map(|(i, (label, state))| format!("\n  {i:>3}  {label}  →  {state:?}"))
                    .collect();
                ("✗", "refuted", format!("{tactic}:{}", steps.concat()))
            }
        };
        println!("  {symbol} {status:<12} {name}  ({detail})");
        record(status, name, &detail);
        matches!(self, Verdict::Refuted { .. } | Verdict::Inconclusive { .. })
            .then(|| format!("theorem `{name}` {status} by {detail}"))
    }
}
