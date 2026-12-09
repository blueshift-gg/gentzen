//! Running `cargo kani` and reading its verdicts back.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
    time::Duration,
};

use crate::{
    progress,
    progress::{dim, elapsed, green, red, yellow},
    report::{Entry, failing, merge, split_marked, tactic_of},
};

/// Must match the `kani::cover!` message in `Forall::by` and `Inductive::by`.
const KANI_COVER: &str = "assume admits at least one input";

/// A gentzen theorem whose Kani proof never reached its tactic's cover.
const NO_TACTIC_RAN: &str = "no `forall(..).by(..)` or `inductive(..).by(..)` ran in this proof";

const KANI_INSTALL: &str = "cargo install --locked kani-verifier && cargo kani setup";

/// Kani proof rows; like every passing row, they name what they trust.
const KANI_PROOF: &str = "a hand-written Kani proof; trusts Kani and CBMC";

const BV_DECIDE_PROOF: &str = "all inputs (Kani); trusts Kani and CBMC";

const CONTRACT_PROOF: &str =
    "every input meeting `requires` meets `ensures` (Kani); trusts Kani and CBMC";

const INDUCTION_PROOF: &str = "every reachable state, by induction (Kani); trusts Kani, CBMC and the `Arbitrary` of state and action";

/// Must match gentzen-tactic's induction assertions; any other failed check is a panic.
const NO_THEOREM: &str = "states no theorem";

const AT_INIT: &str = "fails at init";

const NOT_INDUCTIVE: &str = "is not inductive";

/// CBMC's checks of a `#[gentzen::invariant]`, present when a harness ran with one.
const LOOP_INVARIANT: [&str; 2] = ["invariant before entry for loop", "invariant after step for loop"];
/// Kani assumes the invariant in place of the loop, so a failure may start from a state no input
/// reaches.
const LOOP_ABSTRACTED: &str = "failed with loop invariants in place of their loops: the invariant may be too weak, or wrong; strengthen it, or find the input with concrete playback";
/// How to see the input of a refuted Kani proof.
const PLAYBACK: &str = "rerun `cargo kani --tests --harness <name> -Z function-contracts -Z stubbing -Z loop-contracts -Z concrete-playback --concrete-playback=print` for the input";

/// One Kani verdict: `(package/module::fn, tactic, status, detail, verification time)`.
pub(crate) type KaniVerdict = (String, String, &'static str, String, Option<Duration>);

/// Runs `cargo kani --tests` for every package at once, naming results `package/module::fn` like
/// `cargo test` does; `harnesses` lists each package's proofs to run, `None` all of them. Returns
/// `false` if Kani itself failed, and the verdicts for `merge_proofs`.
pub(crate) fn run_kani(
    packages: &[String],
    harnesses: Option<&BTreeMap<String, Vec<String>>>,
    timeout_secs: u64,
    required: bool,
) -> (bool, Vec<KaniVerdict>) {
    if kani_version().is_none() {
        let (mark, verb) = if required {
            (red("✗"), "cannot prove bv_decide or induction theorems")
        } else {
            (yellow("~"), "skipped Kani")
        };
        progress::say(&format!(
            "  {mark} {verb}: Kani is not installed ({KANI_INSTALL})"
        ));
        return (!required, Vec::new());
    }
    let jobs = packages.iter().filter_map(|package| {
        let names = harnesses.map(|h| h.get(package).map_or(&[][..], Vec::as_slice));
        (!names.is_some_and(<[String]>::is_empty)).then_some((package.as_str(), names))
    });
    // Live lines name the package only when there is more than one.
    let multiple = packages.len() > 1;
    // Every package shares `target/kani`, so cargo builds them one at a time; their proofs run
    // in parallel.
    std::thread::scope(|scope| {
        let runs: Vec<_> = jobs
            .map(|(package, names)| {
                scope.spawn(move || {
                    let shown_package = if multiple {
                        format!("{package}/")
                    } else {
                        String::new()
                    };
                    run_kani_package(package, &shown_package, names, timeout_secs)
                })
            })
            .collect();
        let (mut ok, mut verdicts) = (true, Vec::new());
        // Joined in package order, so the merged report does not depend on which finished first.
        for run in runs {
            let (package_ok, package_verdicts) = run
                .join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic));
            ok &= package_ok;
            verdicts.extend(package_verdicts);
        }
        (ok, verdicts)
    })
}

/// Merges `run_kani`'s verdicts into the report; after `cargo test`'s, which they replace.
pub(crate) fn merge_proofs(report: &mut BTreeMap<String, Entry>, verdicts: &[KaniVerdict]) {
    for (name, tactic, status, detail, took) in verdicts {
        merge_kani(report, name, status, tactic, detail, *took);
    }
}

/// One package's Kani run: `false` if Kani itself failed, and its verdicts.
fn run_kani_package(
    package: &str,
    shown_package: &str,
    harnesses: Option<&[String]>,
    timeout_secs: u64,
) -> (bool, Vec<KaniVerdict>) {
    let mut cmd = Command::new("cargo");
    // Contracts, `uses` (stub_verified) and `#[gentzen::invariant]` need these; other proofs
    // ignore them.
    cmd.args(["kani", "--tests", "-p", package]);
    cmd.args(["-Z", "function-contracts", "-Z", "stubbing", "-Z", "loop-contracts"]);
    if timeout_secs > 0 {
        // Kani 0.68 keeps `--harness-timeout` behind its unstable-options gate.
        cmd.args([
            "-Z",
            "unstable-options",
            "--harness-timeout",
            &format!("{timeout_secs}s"),
        ]);
    }
    if let Some(harnesses) = harnesses {
        cmd.arg("--exact");
        for harness in harnesses {
            cmd.args(["--harness", harness]);
        }
    }
    // The spinner names the proof in progress; verdicts appear only in the report.
    let building = if shown_package.is_empty() {
        "building for Kani".to_owned()
    } else {
        format!("building {package} for Kani")
    };
    let output = progress::run(&building, &mut cmd, |line, ticker| {
        let line = line.trim();
        if let Some(name) = line
            .strip_prefix("Checking harness ")
            .and_then(|rest| rest.strip_suffix("..."))
        {
            let shown = split_marked(name).map_or_else(|| name.to_owned(), |(_, shown)| shown);
            ticker.set(&format!("proving {shown_package}{shown}"));
        } else if line.starts_with("VERIFICATION:- ") {
            ticker.set("finishing Kani");
        }
    });
    let Some(output) = output else {
        return (false, Vec::new());
    };
    let (stdout, stderr) = (&output.stdout, &output.stderr);
    let results = parse_kani(stdout);
    // A non-zero exit is explained only by a harness that failed; anything else is a tool error.
    let ok = output.status.success() || results.iter().any(|(_, _, status, ..)| failing(status));
    if !ok {
        progress::say(&format!(
            "  {} cargo kani failed for {package} {}",
            red("✗"),
            dim(&elapsed(output.took))
        ));
        output.dump();
        if stdout.contains("duplicate lang item")
            || stderr.contains("duplicate lang item")
            || stderr.contains("build-std")
        {
            progress::say_err(
                "hint: a parent .cargo/config.toml likely sets `[unstable] build-std`; run `cargo gentzen doctor`\n",
            );
        }
    }
    let verdicts = results.into_iter().map(|(name, tactic, status, detail, took)| {
        (format!("{package}/{name}"), tactic, status, detail, took)
    });
    (ok, verdicts.collect())
}

/// Kani's proof replaces `cargo test`'s sample of the same theorem, and nothing else.
fn merge_kani(
    report: &mut BTreeMap<String, Entry>,
    name: &str,
    status: &str,
    tactic: &str,
    detail: &str,
    took: Option<Duration>,
) {
    // Kani's row shows Kani's time, not the time of a `cargo test` row it replaces.
    let merge_timed = |report: &mut BTreeMap<String, Entry>, detail: &str| {
        merge(report, name, status, tactic, detail);
        if let Some(entry) = report.get_mut(name) {
            entry.took = took;
        }
    };
    // An `Inductive`'s theorems are rows `name: theorem`; one induction proof covers all of them.
    let theorem = format!("{name}: ");
    let induction = tactic == "induction";
    let mut rows = report
        .iter_mut()
        .filter(|(row, _)| *row == name || (induction && row.starts_with(&theorem)))
        .peekable();
    if rows.peek().is_none() {
        return merge_timed(report, detail);
    }
    if status != "proved" {
        // Under `uses`, a failure may be a contract too weak for the proof, not a real bug.
        let uses = rows.find_map(|(_, row)| (!row.uses.is_empty()).then(|| row.uses.clone()));
        let detail = match uses {
            Some(uses) => format!(
                "{detail}; proved against the contracts of {uses}, not their bodies: a contract too weak also fails here"
            ),
            None => detail.to_owned(),
        };
        // Kani failing the theorem `cargo test` sampled is one theorem, not a name recorded twice;
        // a failure `cargo test` already found is concrete, so it stays.
        match report.get_mut(name) {
            Some(existing) if !failing(&existing.status) => {
                (existing.status, existing.tactic, existing.detail, existing.took) =
                    (status.to_owned(), tactic.to_owned(), detail, took);
            }
            Some(_) => {}
            None => merge_timed(report, &detail),
        }
        return;
    }
    for (_, existing) in rows {
        if !existing.ambiguous && existing.status == "sampled" {
            // A proof that assumed contracts is only as good as their own proofs.
            let detail = match existing.uses.as_str() {
                "" => detail.to_owned(),
                uses => format!("{detail}, and the contracts of {uses} (see their own rows)"),
            };
            (existing.status, existing.tactic, existing.detail, existing.took) =
                (status.to_owned(), tactic.to_owned(), detail, took);
        }
    }
}

/// An induction proof's failed checks as `(status, detail)`, the most basic failure first.
fn induction_failure(failed: &[&str]) -> (&'static str, String) {
    let find = |what: &str| failed.iter().find(|check| check.contains(what));
    if let Some(check) = find(NO_THEOREM) {
        return ("error", format!("{check}: add a `.theorem(..)`"));
    }
    if let Some(check) = find(AT_INIT) {
        return (
            "refuted",
            format!("{check} (theorems numbered in the order stated)"),
        );
    }
    // A counterexample to induction need not be reachable; then the theorems are too weak.
    let explained = match find(NOT_INDUCTIVE) {
        Some(check) => format!(
            "{check} (theorems numbered in the order stated): counterexample to induction, a step from a state where all theorems hold breaks it; if that state is unreachable, strengthen the theorems"
        ),
        None => format!(
            "{}: a panic in the step, or in a theorem evaluated at init or on any state",
            failed[0]
        ),
    };
    (
        "refuted",
        format!("{explained}. Find the state: {PLAYBACK}"),
    )
}

/// Reads Kani's per-harness results as `(harness, tactic, status, detail, verification time)`.
fn parse_kani(text: &str) -> Vec<KaniVerdict> {
    let mut results = Vec::new();
    let (mut harness, mut status, mut vacuous, mut covered) = (None, "", false, false);
    let mut looped = false;
    // Failed checks, e.g. "theorem 2 is not inductive"; they explain an induction failure.
    let mut failed = Vec::new();
    for line in text.lines().map(str::trim) {
        if let Some(name) = line
            .strip_prefix("Checking harness ")
            .and_then(|rest| rest.strip_suffix("..."))
        {
            (harness, vacuous, covered, looped) = (Some(name), false, false, false);
            failed.clear();
        } else if LOOP_INVARIANT.iter().any(|check| line.contains(check)) {
            looped = true;
        } else if let Some(check) = line.strip_prefix("- Status: ") {
            status = check;
        } else if line.contains(KANI_COVER) {
            covered = true;
            // Kani reports UNREACHABLE (or UNSATISFIABLE) when `assume` excludes every input.
            vacuous |= status != "SATISFIED";
        } else if let Some(check) = line
            .strip_prefix("Failed Checks:")
            .filter(|_| !line.contains("unwinding assertion") && !line.contains("unsupported"))
        {
            // Kani quotes assertion messages, not built-in checks like overflow.
            failed.push(check.trim().trim_matches('"'));
        } else if let Some(result) = line.strip_prefix("VERIFICATION:- ") {
            let Some(harness) = harness.take() else {
                continue;
            };
            let marked = split_marked(harness);
            let theorem = marked.is_some();
            let induction = marked
                .as_ref()
                .is_some_and(|(tactic, _)| *tactic == "induction");
            let real_failure = !failed.is_empty();
            if induction && !result.starts_with("SUCCESSFUL") && real_failure {
                let (status, detail) = induction_failure(&failed);
                let (_, shown) = marked.expect("an induction harness is a theorem");
                results.push((shown, "induction".to_owned(), status, detail, None));
                continue;
            }
            let verdict = match (result.starts_with("SUCCESSFUL"), vacuous, real_failure) {
                // Every theorem's `forall(..).by(..)` or `inductive(..).by(..)` runs the cover; a
                // hand-written proof has none.
                (true, _, _) if !covered && theorem => ("error", NO_TACTIC_RAN),
                (true, _, _) if !covered => ("proved", KANI_PROOF),
                (true, false, _) if induction => ("proved", INDUCTION_PROOF),
                (true, false, _) if tactic_of(&marked) == "contract" => ("proved", CONTRACT_PROOF),
                (true, false, _) => ("proved", BV_DECIDE_PROOF),
                (true, true, _) if induction => (
                    "vacuous",
                    "no step is enabled from any state where the theorems hold",
                ),
                (true, true, _) if tactic_of(&marked) == "contract" => {
                    ("vacuous", "no input meets `requires`")
                }
                (true, true, _) => ("vacuous", "`assume` excludes every input"),
                (false, _, true) if looped => ("inconclusive", LOOP_ABSTRACTED),
                (false, _, true) => ("refuted", PLAYBACK),
                (false, _, false) => (
                    "inconclusive",
                    "Kani hit loop unwinding or an unsupported construct",
                ),
            };
            // Hand-written Kani proofs keep their own name, under the tactic `kani`.
            let (tactic, shown) = marked.unwrap_or(("kani", harness.to_owned()));
            // A failure leads with the check Kani saw fail, e.g. an `ensures` clause.
            let detail = match (verdict.0, failed.first()) {
                (_, Some(check)) => format!("{check}: {}", verdict.1),
                _ => verdict.1.to_owned(),
            };
            results.push((shown, tactic.to_owned(), verdict.0, detail, None));
        } else if let Some(secs) = line
            .strip_prefix("Verification Time: ")
            .and_then(|rest| rest.strip_suffix('s'))
        {
            // Kani prints it after the harness's VERIFICATION line; the first one is that
            // harness's.
            let took = secs.parse().ok().and_then(|secs| Duration::try_from_secs_f64(secs).ok());
            if let Some(last) = results.last_mut().filter(|last| last.4.is_none()) {
                last.4 = took;
            }
        } else if line.starts_with("CBMC timed out")
            || line.starts_with("CBMC appears to have run out of memory")
        {
            // Kani prints these after the FAILED line of the harness that ran out of time or
            // memory.
            let detail = if line.contains("memory") {
                "Kani ran out of memory; simplify the claim"
            } else {
                "Kani timed out; raise `--timeout` or simplify the claim"
            };
            if let Some(last) = results.last_mut() {
                (last.2, last.3) = ("inconclusive", detail.to_owned());
            }
        }
    }
    results
}

/// The first line of `cargo kani --version`, or `None` if Kani is not installed.
pub(crate) fn kani_version() -> Option<String> {
    let out = Command::new("cargo")
        .args(["kani", "--version"])
        .output()
        .ok()?;
    let version = String::from_utf8_lossy(&out.stdout);
    out.status
        .success()
        .then(|| version.lines().next().unwrap_or("kani").to_owned())
}

pub(crate) fn doctor() -> ExitCode {
    let kani = kani_version();
    match &kani {
        Some(version) => println!("  {} {version}", green("✓")),
        None => println!("  {} Kani missing: {KANI_INSTALL}", red("✗")),
    }
    let kani_ok = kani.is_some();
    // Optional: without it `fuzz` theorems stay random samples.
    if crate::fuzz::bolero_installed() {
        println!("  {} cargo-bolero, for fuzz", green("✓"));
    } else {
        let install = crate::fuzz::BOLERO_INSTALL;
        println!(
            "  {} cargo-bolero missing, so `fuzz` only samples: {install}",
            yellow("~")
        );
    }
    let blocking = std::env::current_dir()
        .ok()
        .and_then(|cwd| build_std_config(&cwd));
    match &blocking {
        Some(path) => println!(
            "  {} {} sets `[unstable] build-std`, which breaks Kani; scope it to the projects that need it",
            red("✗"),
            path.display()
        ),
        None => println!("  {} no `build-std` in parent cargo configs", green("✓")),
    }
    if kani_ok && blocking.is_none() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// First `.cargo/config.toml` at or above `dir` with an active `build-std` key.
fn build_std_config(dir: &Path) -> Option<PathBuf> {
    let is_key = |line: &str| {
        line.trim_start()
            .strip_prefix("build-std")
            .is_some_and(|rest| rest.trim_start().starts_with('='))
    };
    dir.ancestors()
        .map(|d| d.join(".cargo/config.toml"))
        .find(|path| std::fs::read_to_string(path).is_ok_and(|text| text.lines().any(is_key)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_kani_results() {
        let out = "Checking harness __gentzen_theorem_bv_decide__proved_one...\n\
                   \t - Status: SATISFIED\n\t - Description: \"assume admits at least one input\"\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Verification Time: 0.25s\n\
                   Checking harness vacuous_one...\n\
                   \t - Status: UNREACHABLE\n\t - Description: \"assume admits at least one input\"\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Checking harness __gentzen_theorem_bv_decide__empty_one...\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Checking harness hand_written...\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Checking harness broken_one...\n\
                   Failed Checks: theorem refuted\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness __gentzen_theorem_induction__weak_one...\n\
                   Failed Checks: attempt to add with overflow\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness __gentzen_theorem_induction__too_weak...\n\
                   Failed Checks: \"theorem 2 is not inductive\"\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness __gentzen_theorem_induction__broken_at_init...\n\
                   Failed Checks: theorem 2 fails at init\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness __gentzen_theorem_induction__no_theorems...\n\
                   Failed Checks: attempt to add with overflow\n\
                   Failed Checks: an `Inductive` states no theorem\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness looped_one...\n\
                   \t - Description: \"Check invariant after step for loop total.0\"\n\
                   Failed Checks: attempt to add with overflow\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness unwound_one...\n\
                   Failed Checks: unwinding assertion loop 0\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness slow_one...\n\
                   CBMC failed\n\
                   VERIFICATION:- FAILED\n\
                   CBMC timed out. You may want to rerun your proof with a larger timeout\n";
        let results = parse_kani(out);
        let statuses: Vec<_> = results
            .iter()
            .map(|(name, tactic, status, ..)| (name.as_str(), tactic.as_str(), *status))
            .collect();
        let expected = [
            ("proved_one", "bv_decide", "proved"),
            ("vacuous_one", "kani", "vacuous"),
            ("empty_one", "bv_decide", "error"),
            ("hand_written", "kani", "proved"),
            ("broken_one", "kani", "refuted"),
            ("weak_one", "induction", "refuted"),
            ("too_weak", "induction", "refuted"),
            ("broken_at_init", "induction", "refuted"),
            ("no_theorems", "induction", "error"),
            ("looped_one", "kani", "inconclusive"),
            ("unwound_one", "kani", "inconclusive"),
            ("slow_one", "kani", "inconclusive"),
        ];
        assert_eq!(statuses, expected);
        assert!(
            results[5]
                .3
                .starts_with("attempt to add with overflow: a panic")
        );
        assert!(results[6].3.starts_with("theorem 2 is not inductive"));
        assert!(results[6].3.contains("strengthen"));
        assert!(results[7].3.starts_with("theorem 2 fails at init"));
        assert!(results[11].3.contains("timed out"));
        // Each time belongs to the harness verified just before it.
        assert_eq!(results[0].4, Some(Duration::from_millis(250)));
        assert_eq!(results[1].4, None);
    }

    #[test]
    fn kani_upgrades_only_an_unambiguous_sample() {
        let mut report = BTreeMap::new();
        merge(&mut report, "sampled", "sampled", "", "");
        merge(&mut report, "twice", "sampled", "", "");
        merge(&mut report, "twice", "sampled", "", "");
        merge(&mut report, "refuted", "refuted", "", "");
        merge(&mut report, "failed", "sampled", "", "");
        merge_kani(&mut report, "failed", "inconclusive", "bv_decide", "", None);
        assert!(!report["failed"].ambiguous);
        merge(&mut report, "inductive: a", "sampled", "", "");
        merge(&mut report, "inductive: b", "sampled", "", "");
        for name in ["sampled", "twice", "refuted"] {
            merge_kani(&mut report, name, "proved", "bv_decide", "kani", None);
        }
        // One induction proof covers every theorem of its `Inductive`.
        let took = Some(Duration::from_secs(3));
        merge_kani(
            &mut report,
            "inductive",
            "proved",
            "induction",
            "kani",
            took,
        );
        // Each of its rows shows the proof's time.
        assert_eq!(report["inductive: a"].took, took);
        assert_eq!(report["inductive: b"].took, took);
        // A finite-model check never becomes a proof, whichever row arrives first.
        for (name, order) in [
            ("checked first", ["checked", "proved"]),
            ("proved first", ["proved", "checked"]),
        ] {
            for status in order {
                merge(&mut report, name, status, "", "");
            }
        }
        let statuses: Vec<_> = report
            .iter()
            .map(|(name, entry)| (name.as_str(), entry.status.as_str()))
            .collect();
        assert_eq!(
            statuses,
            [
                ("checked first", "checked"),
                ("failed", "inconclusive"),
                ("inductive: a", "proved"),
                ("inductive: b", "proved"),
                ("proved first", "checked"),
                ("refuted", "refuted"),
                ("sampled", "proved"),
                ("twice", "sampled")
            ]
        );
    }
}
