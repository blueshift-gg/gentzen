//! Prints verdicts and, when `cargo gentzen` sets `GENTZEN_REPORT`, records them for its report.

use std::cell::{Cell, RefCell};
use std::fmt::Debug;
use std::fs::OpenOptions;
use std::io::Write;
use std::path::Path;

use crate::Verdict;

/// The running theorem's name, else the test's: libtest names its thread after the test.
pub(crate) fn test_name() -> Option<String> {
    let theorem = THEOREM.with(|theorem| theorem.borrow().clone());
    theorem.or_else(|| {
        std::thread::current()
            .name()
            .filter(|name| *name != "main")
            .map(str::to_owned)
    })
}

thread_local! {
    /// Set by `run_theorem` while a `#[gentzen::theorem]` runs.
    static THEOREM: RefCell<Option<String>> = const { RefCell::new(None) };
    /// Verdicts (all, failing) recorded on this test thread, so `run_theorem` can check its body.
    /// shortcut: verdicts from threads the body spawns are not counted; scope them if tactics go parallel.
    static RECORDED: Cell<(usize, usize)> = const { Cell::new((0, 0)) };
}

/// Runs a `#[gentzen::theorem]` body: checking nothing, or panicking without a recorded
/// failure, records an `error` so the report never shows a broken theorem as passing.
#[doc(hidden)]
pub fn run_theorem<R: Conclusion>(
    package: &str,
    path: &str,
    doc: &str,
    body: impl FnOnce() -> R,
) -> R {
    // Kani proofs record nothing; the guard is for `cargo test` runs.
    #[cfg(kani)]
    {
        let _ = (package, path, doc);
        return body();
    }
    #[cfg(not(kani))]
    {
        // `path` is `module_path!()::fn`; the crate segment is replaced by the package, which
        // keeps names unique across packages and matches `cargo gentzen`'s Kani names.
        let name = format!(
            "{package}/{}",
            path.split_once("::").map_or(path, |(_, rest)| rest)
        );
        // The first paragraph of the doc comment, as one line.
        let lines = doc
            .lines()
            .map(str::trim)
            .skip_while(|line| line.is_empty());
        let summary: Vec<&str> = lines.take_while(|line| !line.is_empty()).collect();
        if !summary.is_empty() {
            write("doc", &name, &summary.join(" "));
        }
        // `cargo gentzen prove` only wants descriptions; Kani does the checking.
        // Both variables, so a stray `GENTZEN_DESCRIBE` cannot make `cargo test` skip theorems.
        if std::env::var_os("GENTZEN_DESCRIBE").is_some_and(|v| v == "1")
            && std::env::var_os("GENTZEN_REPORT").is_some()
        {
            return R::skipped();
        }
        THEOREM.with(|theorem| theorem.replace(Some(name.clone())));
        let (recorded, failed) = RECORDED.with(Cell::get);
        let result = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)) {
            Ok(result) => result,
            Err(payload) => {
                THEOREM.with(|theorem| theorem.take());
                if RECORDED.with(Cell::get).1 == failed {
                    record("error", &name, panic_message(&*payload));
                }
                std::panic::resume_unwind(payload);
            }
        };
        THEOREM.with(|theorem| theorem.take());
        if let (Some(err), true) = (result.error(), RECORDED.with(Cell::get).1 == failed) {
            record("error", &name, &format!("returned Err: {err}"));
        } else if RECORDED.with(Cell::get).0 == recorded {
            let detail = "no theorem checked: missing `.theorem(..)`, `.run()` or `.by(..)`";
            record("error", &name, detail);
            panic!("{detail}");
        }
        result
    }
}

/// What a theorem fn may return, as with `#[test]`: `()` or a `Result` whose `Err` fails it.
#[doc(hidden)]
pub trait Conclusion {
    fn error(&self) -> Option<String>;
    /// The value of a theorem that was not run.
    fn skipped() -> Self;
}
impl Conclusion for () {
    fn error(&self) -> Option<String> {
        None
    }
    fn skipped() -> Self {}
}
impl<E: Debug> Conclusion for Result<(), E> {
    fn error(&self) -> Option<String> {
        self.as_ref().err().map(|err| format!("{err:?}"))
    }
    fn skipped() -> Self {
        Ok(())
    }
}

pub(crate) fn panic_message(payload: &(dyn std::any::Any + Send)) -> &str {
    if payload.is::<crate::Rejected>() {
        return "`assume` failed outside a `forall` claim";
    }
    let message = payload.downcast_ref::<String>().map(String::as_str);
    message
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("panicked")
}

/// Appends `status \t name \t detail` to `$GENTZEN_REPORT/verdicts.tsv`.
pub(crate) fn record(status: &str, name: &str, detail: &str) {
    let failing = matches!(status, "refuted" | "inconclusive" | "error");
    RECORDED.with(|n| n.set((n.get().0 + 1, n.get().1 + usize::from(failing))));
    write(status, name, detail);
}

/// One `kind \t name \t text` line; `doc` lines carry a theorem's description, not a verdict.
fn write(status: &str, name: &str, detail: &str) {
    let Some(dir) = std::env::var_os("GENTZEN_REPORT") else {
        return;
    };
    let clean = |s: &str| s.replace(['\t', '\n'], " ");
    let line = format!("{status}\t{}\t{}\n", clean(name), clean(detail));
    // A single append-mode write per line keeps parallel test threads from interleaving.
    let path = Path::new(&dir).join("verdicts.tsv");
    let written = OpenOptions::new()
        .create(true)
        .append(true)
        .open(&path)
        .and_then(|mut f| f.write_all(line.as_bytes()));
    if let Err(err) = written {
        eprintln!(
            "gentzen: cannot record verdict in {}: {err}",
            path.display()
        );
    }
}

impl<S: Debug> Verdict<S> {
    /// Prints and records this verdict; returns the failure message if it fails the theorem.
    pub(crate) fn report(&self, name: &str, tactic: &str) -> Option<String> {
        let (symbol, status, detail) = match self {
            Verdict::Proved { states } => ("✓", "proved", format!("{tactic}: all {states} cases")),
            Verdict::Bounded { states, depth } => (
                "~",
                "bounded",
                format!("{tactic}: {states} states, depth ≤ {depth}"),
            ),
            Verdict::Sampled { runs } => ("~", "sampled", format!("{tactic}: {runs} runs")),
            Verdict::Sorry { reason } => ("?", "sorry", reason.clone()),
            Verdict::Inconclusive { states } => (
                "✗",
                "inconclusive",
                format!(
                    "{tactic}: gave up after {states} states; raise the budget or accept a bound with `.depth(n)`"
                ),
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
