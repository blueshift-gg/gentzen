//! Prints verdicts and, when `cargo gentzen` sets `GENTZEN_REPORT`, records them for its report.

use std::{
    cell::{Cell, RefCell},
    fmt::Debug,
    fs::OpenOptions,
    io::Write,
    path::Path,
    time::Instant,
};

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
    /// While a `#[gentzen::theorem]` runs: when it started or last recorded a verdict, so each
    /// verdict's time is what its theorem spent since the one before.
    static SINCE: Cell<Option<Instant>> = const { Cell::new(None) };
}

/// Runs a `#[gentzen::theorem]` body: checking nothing, or panicking without a recorded
/// failure, records an `error` so the report never shows a broken theorem as passing.
/// `uses` names the contracts its Kani proof assumes instead of running their bodies.
#[doc(hidden)]
pub fn run_theorem(package: &str, path: &str, doc: &str, uses: &str, body: impl FnOnce()) {
    // Kani proofs record nothing; the guard is for `cargo test` runs.
    #[cfg(kani)]
    {
        let _ = (package, path, doc, uses);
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
            write("doc", &name, "", &summary.join(" "));
        }
        if !uses.is_empty() {
            write("uses", &name, "", uses);
        }
        THEOREM.with(|theorem| theorem.replace(Some(name.clone())));
        SINCE.set(Some(Instant::now()));
        let (recorded, failed) = RECORDED.with(Cell::get);
        if let Err(payload) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(body)) {
            THEOREM.with(|theorem| theorem.take());
            if RECORDED.with(Cell::get).1 == failed {
                record("error", &name, "", panic_message(&*payload));
            }
            SINCE.set(None);
            std::panic::resume_unwind(payload);
        }
        THEOREM.with(|theorem| theorem.take());
        if RECORDED.with(Cell::get).0 == recorded {
            let detail = "no theorem checked: the spec has no `.theorem(..)`";
            record("error", &name, "", detail);
            SINCE.set(None);
            panic!("{detail}");
        }
        SINCE.set(None);
    }
}

/// A panic's message, as tactics report it.
#[doc(hidden)]
pub fn panic_message(payload: &(dyn std::any::Any + Send)) -> &str {
    if payload.is::<crate::Rejected>() {
        return "`assume` failed outside a `forall` claim";
    }
    let message = payload.downcast_ref::<String>().map(String::as_str);
    message
        .or_else(|| payload.downcast_ref::<&str>().copied())
        .unwrap_or("panicked")
}

/// Statuses that fail a theorem; cargo-gentzen's `failing` must match, plus its Kani `vacuous`.
fn failing(status: &str) -> bool {
    matches!(status, "refuted" | "inconclusive" | "unreachable" | "error")
}

/// Appends `status \t name \t tactic \t detail` to `$GENTZEN_REPORT/verdicts.tsv`.
pub(crate) fn record(status: &str, name: &str, tactic: &str, detail: &str) {
    let failed = usize::from(failing(status));
    RECORDED.with(|n| n.set((n.get().0 + 1, n.get().1 + failed)));
    write(status, name, tactic, detail);
    // Only inside a theorem: a plain test has no start to time from.
    if let Some(since) = SINCE.get() {
        let now = Instant::now();
        let secs = now.duration_since(since).as_secs_f64();
        write("time", name, tactic, &format!("{secs}"));
        SINCE.set(Some(now));
    }
}

/// One `kind \t name \t tactic \t text` line; `doc` lines carry a description, `time` lines the
/// seconds the verdict just before took, not a verdict.
/// cargo-gentzen reads these four fields.
fn write(status: &str, name: &str, tactic: &str, detail: &str) {
    let Some(dir) = std::env::var_os("GENTZEN_REPORT") else {
        return;
    };
    let clean = |s: &str| s.replace(['\t', '\n'], " ");
    let line = format!(
        "{status}\t{}\t{}\t{}\n",
        clean(name),
        clean(tactic),
        clean(detail)
    );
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
    /// Prints and records this verdict with what it `trusts`; returns the failure message if
    /// it fails the theorem.
    pub(crate) fn report(&self, name: &str, tactic: &str, trusts: &str) -> Option<String> {
        let (symbol, status, detail) = match self {
            Verdict::Checked { states } => (
                "✓",
                "checked",
                format!("all {states} states of a finite model (the listed arguments)"),
            ),
            Verdict::Reached { trace } => {
                let labels: Vec<_> = trace
                    .iter()
                    .skip(1)
                    .map(|(label, _)| label.as_str())
                    .collect();
                let steps = trace.len() - 1;
                let path = labels.join(" → ");
                ("✓", "proved", format!("reached in {steps} steps: {path}"))
            }
            Verdict::Unreachable { states } => (
                "✗",
                "unreachable",
                format!("no step among all {states} reachable states satisfies it"),
            ),
            Verdict::Bounded { states, depth } => {
                ("~", "bounded", format!("{states} states, depth ≤ {depth}"))
            }
            Verdict::Exhausted { inputs } => {
                ("✓", "proved", format!("all {inputs} inputs, by exhaustion"))
            }
            Verdict::Interleaved { executions } => (
                "✓",
                "checked",
                format!("all {executions} thread interleavings"),
            ),
            Verdict::Sampled { runs } => ("~", "sampled", format!("{runs} runs")),
            Verdict::Sorry { reason } => ("?", "sorry", reason.clone()),
            Verdict::Inconclusive { states } => (
                "✗",
                "inconclusive",
                format!("no verdict within its budget ({states} states, walks or executions)"),
            ),
            Verdict::Refuted { trace } => {
                let steps: Vec<_> = trace
                    .iter()
                    .enumerate()
                    .map(|(i, (label, state))| format!("\n  {i:>3}  {label}  →  {state:?}"))
                    .collect();
                ("✗", "refuted", format!("counterexample:{}", steps.concat()))
            }
        };
        // A passing verdict is only as good as what it trusts; sorry and failures claim nothing.
        let passing = !failing(status) && status != "sorry";
        let detail = match passing && !trusts.is_empty() {
            true => format!("{detail}; trusts {trusts}"),
            false => detail,
        };
        println!("  {symbol} {status:<12} {tactic:<10} {name}  ({detail})");
        record(status, name, tactic, &detail);
        failing(status).then(|| format!("theorem `{name}` {status} by {tactic}: {detail}"))
    }
}
