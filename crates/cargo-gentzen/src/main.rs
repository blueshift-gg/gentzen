//! `cargo gentzen`: runs every tactic and prints one report of what is proved, sampled or refuted.

mod progress;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use progress::{bold, cyan, dim, elapsed, green, red, yellow};

const USAGE: &str = "usage: cargo gentzen [test | prove | doctor] [--timeout SECS] [filter]

  (none)   cargo test tactics, then Kani proofs, merged into one report
  test     only cargo test tactics (decide, plausible)
  prove    only Kani proofs (bv_decide)
  doctor   check that Kani can run here

  --timeout SECS   per-proof Kani limit, default 300; 0 = none. Timed-out proofs are inconclusive";

const DEFAULT_TIMEOUT_SECS: u64 = 300;

/// Must match the `kani::cover!` message in gentzen-core's `Forall::by`.
const KANI_COVER: &str = "assume admits at least one input";
const KANI_INSTALL: &str = "cargo install --locked kani-verifier && cargo kani setup";

/// One theorem's verdict. Statuses are the strings gentzen-core's `report.rs` records.
#[derive(Debug)]
struct Entry {
    status: String,
    detail: String,
    /// Recorded more than once (same test name in several binaries, or several `forall` in one test).
    ambiguous: bool,
}

fn failing(status: &str) -> bool {
    matches!(status, "refuted" | "inconclusive" | "vacuous" | "error")
}

/// Failures outrank everything; evidence outranks proof, so merging never overstates.
fn rank(status: &str) -> u8 {
    match status {
        "proved" => 0,
        status if failing(status) => 2,
        _ => 1,
    }
}

/// Keeps the weakest verdict when a name is recorded twice.
fn merge(report: &mut BTreeMap<String, Entry>, name: &str, status: &str, detail: &str) {
    let entry = Entry { status: status.to_owned(), detail: detail.to_owned(), ambiguous: false };
    match report.get_mut(name) {
        None => {
            report.insert(name.to_owned(), entry);
        }
        Some(existing) => {
            existing.ambiguous = true;
            if rank(status) >= rank(&existing.status) {
                (existing.status, existing.detail) = (entry.status, entry.detail);
            }
        }
    }
}

fn main() -> ExitCode {
    // cargo invokes subcommands as `cargo-gentzen gentzen <args>`.
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|arg| arg == "gentzen") {
        args.remove(0);
    }
    let mut timeout_secs = DEFAULT_TIMEOUT_SECS;
    if let Some(at) = args.iter().position(|arg| arg == "--timeout" || arg.starts_with("--timeout=")) {
        let (value, len) = match args[at].strip_prefix("--timeout=") {
            Some(value) => (Some(value), 1),
            None => (args.get(at + 1).map(String::as_str), 2),
        };
        // Kani parses the limit as u32 seconds.
        let Some(secs) = value.and_then(|value| value.parse::<u32>().ok()) else {
            eprintln!("--timeout needs a number of seconds\n\n{USAGE}");
            return ExitCode::FAILURE;
        };
        timeout_secs = secs.into();
        args.drain(at..at + len);
    }
    if args.iter().any(|arg| arg.starts_with('-') && arg != "-h" && arg != "--help") {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    }
    let (mode, rest) = match args.first().map(String::as_str) {
        Some("-h" | "--help") => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        Some(mode @ ("test" | "prove" | "doctor")) => (mode, &args[1..]),
        _ => ("all", &args[..]),
    };
    if rest.len() > 1 || (mode == "doctor" && !rest.is_empty()) {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    }
    if mode == "doctor" {
        return doctor();
    }
    let filter = rest.first().map(String::as_str);

    let mut report = BTreeMap::new();
    let mut ok = true;
    if mode != "prove" {
        ok &= run_tests(filter, &mut report);
    }
    if mode != "test" {
        ok &= run_kani(filter, timeout_secs, &mut report, mode == "prove");
    }
    print_report(&report);
    let failed = report.values().any(|entry| failing(&entry.status));
    if ok && !failed { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// Runs `cargo test` with `GENTZEN_REPORT` set and loads the verdicts the tests recorded.
fn run_tests(filter: Option<&str>, report: &mut BTreeMap<String, Entry>) -> bool {
    let dir = std::env::temp_dir().join(format!("gentzen-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(err) = std::fs::create_dir_all(&dir) {
        eprintln!("cannot create {}: {err}", dir.display());
        return false;
    }
    let mut cmd = Command::new("cargo");
    cmd.args(["test", "-q"]).args(filter).env("GENTZEN_REPORT", &dir);
    let Some(output) = progress::run("cargo test", &mut cmd, |_, _| {}) else { return false };
    if output.status.success() {
        println!("  {} cargo test {}", green("✓"), dim(&elapsed(output.took)));
    } else {
        println!("  {} cargo test failed {}", red("✗"), dim(&elapsed(output.took)));
        output.dump();
    }
    let recorded = match std::fs::read_to_string(dir.join("verdicts.tsv")) {
        Ok(text) => text,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => String::new(),
        Err(err) => {
            eprintln!("cannot read recorded verdicts: {err}");
            return false;
        }
    };
    for line in recorded.lines() {
        let mut fields = line.splitn(3, '\t');
        if let (Some(status), Some(name), Some(detail)) = (fields.next(), fields.next(), fields.next()) {
            merge(report, name, status, detail);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    output.status.success()
}

/// Runs `cargo kani --tests`; a proof upgrades only an unambiguous `sampled` verdict.
fn run_kani(filter: Option<&str>, timeout_secs: u64, report: &mut BTreeMap<String, Entry>, required: bool) -> bool {
    let installed = Command::new("cargo").args(["kani", "--version"]).output().is_ok_and(|out| out.status.success());
    if !installed {
        println!("  {} skipped Kani: not installed ({KANI_INSTALL})", yellow("~"));
        return !required;
    }
    let mut cmd = Command::new("cargo");
    cmd.args(["kani", "--tests"]);
    if timeout_secs > 0 {
        // Kani 0.68 keeps `--harness-timeout` behind its unstable-options gate.
        cmd.args(["-Z", "unstable-options", "--harness-timeout", &format!("{timeout_secs}s")]);
    }
    if let Some(filter) = filter {
        cmd.args(["--harness", filter]);
    }
    // Collects one harness's lines so the live verdict comes from the same `parse_kani` as the report.
    let (mut block, mut started) = (String::new(), Instant::now());
    let output = progress::run("building for Kani", &mut cmd, |line, ticker| {
        if let Some(name) = line.trim().strip_prefix("Checking harness ").and_then(|rest| rest.strip_suffix("...")) {
            ticker.set(&format!("proving {name}"));
            (block, started) = (String::new(), Instant::now());
        }
        block.push_str(line);
        block.push('\n');
        if line.trim().starts_with("VERIFICATION:- ") {
            for (name, status, _) in parse_kani(&block) {
                let mark = if status == "proved" { "✓" } else { "✗" };
                ticker.line(&format!("  {} {name} {}", by_status(status, mark), dim(&elapsed(started.elapsed()))));
            }
            ticker.set("finishing Kani");
        }
    });
    let Some(output) = output else { return false };
    let (stdout, stderr) = (&output.stdout, &output.stderr);
    if stderr.contains("Failed to match the following harness") {
        println!("  {} no Kani proof matches `{}`", yellow("~"), filter.unwrap_or_default());
        return !required;
    }
    let results = parse_kani(stdout);
    for (name, status, detail) in &results {
        match report.get(name.as_str()) {
            Some(existing) if *status == "proved" && (existing.ambiguous || existing.status != "sampled") => {}
            _ => merge(report, name, status, detail),
        }
    }
    // A non-zero exit is explained only by a harness that failed; anything else is a tool error.
    if !output.status.success() && !results.iter().any(|(_, status, _)| failing(status)) {
        println!("  {} cargo kani failed {}", red("✗"), dim(&elapsed(output.took)));
        output.dump();
        if stdout.contains("duplicate lang item") || stderr.contains("duplicate lang item") || stderr.contains("build-std") {
            eprintln!("hint: a parent .cargo/config.toml likely sets `[unstable] build-std`; run `cargo gentzen doctor`");
        }
        return false;
    }
    true
}

/// Reads Kani's per-harness results as `(harness, status, detail)`.
fn parse_kani(text: &str) -> Vec<(String, &'static str, &'static str)> {
    let mut results = Vec::new();
    let (mut harness, mut status, mut vacuous, mut real_failure) = (None, "", false, false);
    for line in text.lines().map(str::trim) {
        if let Some(name) = line.strip_prefix("Checking harness ").and_then(|rest| rest.strip_suffix("...")) {
            (harness, vacuous, real_failure) = (Some(name.to_owned()), false, false);
        } else if let Some(check) = line.strip_prefix("- Status: ") {
            status = check;
        } else if line.contains(KANI_COVER) && status != "SATISFIED" {
            // Kani reports UNREACHABLE (or UNSATISFIABLE) when `assume` excludes every input.
            vacuous = true;
        } else if line.starts_with("Failed Checks:") && !line.contains("unwinding assertion") && !line.contains("unsupported") {
            real_failure = true;
        } else if let Some(result) = line.strip_prefix("VERIFICATION:- ") {
            let Some(name) = harness.take() else { continue };
            let verdict = match (result.starts_with("SUCCESSFUL"), vacuous, real_failure) {
                (true, false, _) => ("proved", "bv_decide: all inputs (Kani)"),
                (true, true, _) => ("vacuous", "bv_decide: `assume` excludes every input"),
                (false, _, true) => ("refuted", "bv_decide: rerun `cargo kani --tests --harness <name> -Z concrete-playback --concrete-playback=print` for the input"),
                (false, _, false) => ("inconclusive", "bv_decide: Kani hit loop unwinding or an unsupported construct"),
            };
            results.push((name, verdict.0, verdict.1));
        } else if line.starts_with("CBMC timed out") || line.starts_with("CBMC appears to have run out of memory") {
            // Kani prints these after the FAILED line of the harness that ran out of time or memory.
            let detail = if line.contains("memory") {
                "bv_decide: Kani ran out of memory; simplify the claim"
            } else {
                "bv_decide: timed out; raise `--timeout` or simplify the claim"
            };
            if let Some(last) = results.last_mut() {
                (last.1, last.2) = ("inconclusive", detail);
            }
        }
    }
    results
}

fn doctor() -> ExitCode {
    let kani = Command::new("cargo").args(["kani", "--version"]).output();
    let kani_ok = kani.as_ref().is_ok_and(|out| out.status.success());
    match &kani {
        Ok(out) if kani_ok => {
            println!("  {} {}", green("✓"), String::from_utf8_lossy(&out.stdout).lines().next().unwrap_or("kani"))
        }
        _ => println!("  {} Kani missing: {KANI_INSTALL}", red("✗")),
    }
    let blocking = std::env::current_dir().ok().and_then(|cwd| build_std_config(&cwd));
    match &blocking {
        Some(path) => println!(
            "  {} {} sets `[unstable] build-std`, which breaks Kani; scope it to the projects that need it",
            red("✗"),
            path.display()
        ),
        None => println!("  {} no `build-std` in parent cargo configs", green("✓")),
    }
    if kani_ok && blocking.is_none() { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// First `.cargo/config.toml` at or above `dir` with an active `build-std` key.
fn build_std_config(dir: &Path) -> Option<PathBuf> {
    let is_key = |line: &str| {
        line.trim_start().strip_prefix("build-std").is_some_and(|rest| rest.trim_start().starts_with('='))
    };
    dir.ancestors()
        .map(|d| d.join(".cargo/config.toml"))
        .find(|path| std::fs::read_to_string(path).is_ok_and(|text| text.lines().any(is_key)))
}

/// Colors `text` by how strong the evidence for `status` is.
fn by_status(status: &str, text: &str) -> String {
    match status {
        "proved" => green(text),
        "sorry" => cyan(text),
        status if failing(status) => red(text),
        _ => yellow(text),
    }
}

fn print_report(report: &BTreeMap<String, Entry>) {
    println!("\n{}", bold("gentzen report"));
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    for (name, entry) in report {
        let symbol = match entry.status.as_str() {
            "proved" => "✓",
            "sorry" => "?",
            status if failing(status) => "✗",
            _ => "~",
        };
        let note = if entry.ambiguous { "; name recorded more than once, weakest verdict shown" } else { "" };
        let status = by_status(&entry.status, &format!("{symbol} {:<12}", entry.status));
        println!("  {status} {name}  {}", dim(&format!("({}{note})", entry.detail)));
        *counts.entry(&entry.status).or_default() += 1;
    }
    let summary: Vec<_> = counts.iter().map(|(status, n)| by_status(status, &format!("{n} {status}"))).collect();
    println!("  {}", if summary.is_empty() { "no theorems found".to_owned() } else { summary.join(&dim(" · ")) });
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_kani_results() {
        let out = "Checking harness proved_one...\n\
                   \t - Status: SATISFIED\n\t - Description: \"assume admits at least one input\"\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Checking harness vacuous_one...\n\
                   \t - Status: UNREACHABLE\n\t - Description: \"assume admits at least one input\"\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Checking harness broken_one...\n\
                   Failed Checks: theorem refuted\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness unwound_one...\n\
                   Failed Checks: unwinding assertion loop 0\n\
                   VERIFICATION:- FAILED\n\
                   Checking harness slow_one...\n\
                   CBMC failed\n\
                   VERIFICATION:- FAILED\n\
                   CBMC timed out. You may want to rerun your proof with a larger timeout\n";
        let results = parse_kani(out);
        let statuses: Vec<_> = results.iter().map(|(name, status, _)| (name.as_str(), *status)).collect();
        let expected = [
            ("proved_one", "proved"),
            ("vacuous_one", "vacuous"),
            ("broken_one", "refuted"),
            ("unwound_one", "inconclusive"),
            ("slow_one", "inconclusive"),
        ];
        assert_eq!(statuses, expected);
        assert!(results[4].2.contains("timed out"));
    }

    #[test]
    fn kani_never_upgrades_ambiguous_or_failed_entries() {
        let mut report = BTreeMap::new();
        merge(&mut report, "twice", "sampled", "");
        merge(&mut report, "twice", "proved", "");
        assert_eq!(report["twice"].status, "sampled");
        assert!(report["twice"].ambiguous);
    }
}
