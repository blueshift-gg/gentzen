//! Running `cargo bolero test` on `fuzz` theorems and reading their verdicts back.

use std::{collections::BTreeMap, process::Command, time::Duration};

use crate::{
    cert, progress,
    progress::{dim, elapsed, red, yellow},
    report::{Entry, split_marked},
};

pub(crate) const BOLERO_INSTALL: &str = "cargo install cargo-bolero -f";

/// One fuzzing verdict: `(package/module::fn, status, detail, fuzzing time)`.
pub(crate) type FuzzVerdict = (String, &'static str, String, Duration);

/// Fuzzes each `(package, test)` for `secs`, one at a time: each run uses every core libFuzzer
/// gets. Returns `false` if cargo-bolero itself failed, and the verdicts for `merge_fuzz`.
pub(crate) fn run_fuzz(
    targets: &[(&str, &str)],
    secs: u64,
    required: bool,
) -> (bool, Vec<FuzzVerdict>) {
    if !bolero_installed() {
        let (mark, verb) = if required {
            (red("✗"), "cannot fuzz")
        } else {
            (
                yellow("~"),
                "skipped fuzzing, `fuzz` rows stay random samples",
            )
        };
        progress::say(&format!(
            "  {mark} {verb}: cargo-bolero is not installed ({BOLERO_INSTALL})"
        ));
        return (!required, Vec::new());
    }
    let target = match cert::target_dir() {
        Ok(target) => target,
        Err(err) => {
            progress::say_err(&format!("{err}\n"));
            return (false, Vec::new());
        }
    };
    let (mut ok, mut verdicts) = (true, Vec::new());
    for (package, test) in targets {
        let Some((_, shown)) = split_marked(test) else {
            continue;
        };
        let name = format!("{package}/{shown}");
        // The corpus persists, so each run starts from the coverage earlier runs reached.
        let dir = target
            .join("gentzen/fuzz")
            .join(name.replace(['/', ':'], "_"));
        let mut cmd = Command::new("cargo");
        cmd.args(["bolero", "test", test, "-p", package]);
        // No sanitizer runs on stable; `dev` keeps overflow checks, which a fuzzer should hit.
        cmd.args([
            "--sanitizer",
            "NONE",
            "--profile",
            "dev",
            "-T",
            &format!("{secs}s"),
        ]);
        // cargo-bolero builds under the cwd otherwise; one build serves every fuzz theorem.
        cmd.arg("--target-dir")
            .arg(target.join("gentzen/fuzz-build"));
        cmd.arg("--corpus-dir").arg(dir.join("corpus"));
        cmd.arg("--crashes-dir").arg(dir.join("crashes"));
        let Some(run) = progress::run(&format!("fuzzing {shown}"), &mut cmd, |_, _| {}) else {
            ok = false;
            continue;
        };
        let output = format!("{}\n{}", run.stdout, run.stderr);
        match verdict(run.status.success(), &output) {
            Some((status, detail)) => verdicts.push((name, status, detail, run.took)),
            None => {
                ok = false;
                progress::say(&format!(
                    "  {} cargo bolero failed on {shown} {}",
                    red("✗"),
                    dim(&elapsed(run.took))
                ));
                run.dump();
            }
        }
    }
    (ok, verdicts)
}

/// A run's verdict from its output; `None` if cargo-bolero failed before fuzzing started.
fn verdict(success: bool, output: &str) -> Option<(&'static str, String)> {
    // libFuzzer's last line on a clean exit: `Done 123 runs in 10 second(s)`.
    let done = output.lines().find_map(|line| {
        let (runs, rest) = line.strip_prefix("Done ")?.split_once(" runs in ")?;
        Some((runs, rest.split_once(' ')?.0))
    });
    if success {
        let (runs, secs) = done?;
        // Runs count inputs an `assume` rejected too: libFuzzer exits before gentzen can tell.
        let detail = format!(
            "{runs} inputs in {secs}s, coverage-guided; trusts bolero's generators and libFuzzer"
        );
        return Some(("sampled", detail));
    }
    // One line: the report prints a row's detail inline.
    let flat = |text: &str| text.split_whitespace().collect::<Vec<_>>().join(" ");
    // bolero prints the (shrunk) failing input and its error, then aborts the process.
    if output.contains("test failed; shrinking input") {
        let failure = output.split_once("Input:").map_or("", |(_, rest)| rest);
        let (input, error) = failure.split_once("Error:").unwrap_or((failure, ""));
        let error = error.lines().map(str::trim).find(|line| !line.is_empty());
        let because = error.map_or_else(String::new, |error| format!(" ({error})"));
        return Some((
            "refuted",
            format!("counterexample: {}{because}", flat(input)),
        ));
    }
    // libFuzzer started but stopped on its own: a timeout, out of memory or a crash.
    let started = output.contains("INFO: Seed:");
    let last = output
        .lines()
        .rev()
        .map(str::trim)
        .find(|line| !line.is_empty());
    started.then(|| {
        (
            "error",
            format!("libFuzzer stopped: {}", flat(last.unwrap_or(""))),
        )
    })
}

/// Merges `run_fuzz`'s verdicts over the random sample `cargo test` recorded for each theorem.
pub(crate) fn merge_fuzz(report: &mut BTreeMap<String, Entry>, verdicts: &[FuzzVerdict]) {
    for (name, status, detail, took) in verdicts {
        // Replaced, not merged: the same theorem run twice is not an ambiguous name.
        let entry = report.entry(name.clone()).or_insert_with(|| Entry {
            status: String::new(),
            tactic: String::new(),
            detail: String::new(),
            ambiguous: false,
            uses: String::new(),
            took: None,
        });
        entry.status = (*status).to_owned();
        entry.tactic = "fuzz".to_owned();
        entry.detail.clone_from(detail);
        entry.took = Some(*took);
    }
}

pub(crate) fn bolero_installed() -> bool {
    let version = Command::new("cargo").args(["bolero", "--version"]).output();
    version.is_ok_and(|out| out.status.success())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_bolero_outcomes() {
        let done = "INFO: Seed: 1\n#2\tINITED cov: 9\nDone 48211 runs in 11 second(s)\n";
        let (status, detail) = verdict(true, done).unwrap();
        assert_eq!(status, "sampled");
        assert!(detail.starts_with("48211 inputs in 11s"));
        let failed = "INFO: Seed: 1\ntest failed; shrinking input...\n======== Test Failure ========\n\
                      Input: \n(\n    [\n        1,\n    ],\n)\nError: \npanicked at claim returned false\n======";
        let (status, detail) = verdict(false, failed).unwrap();
        assert_eq!(status, "refuted");
        assert_eq!(
            detail,
            "counterexample: ( [ 1, ], ) (panicked at claim returned false)"
        );
        let timeout = "INFO: Seed: 1\n==1== ERROR: libFuzzer: timeout after 10 seconds\n";
        assert_eq!(verdict(false, timeout).unwrap().0, "error");
        assert!(verdict(false, "error: no such command: `bolero`").is_none());
    }
}
