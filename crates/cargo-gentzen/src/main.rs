//! `cargo gentzen`: runs every tactic and prints one report of what is proved, checked, sampled
//! or refuted.

mod cert;
mod fuzz;
mod kani;
mod progress;
mod report;

use std::{
    collections::{BTreeMap, BTreeSet},
    process::{Command, ExitCode},
    time::{Duration, Instant},
};

use fuzz::{merge_fuzz, run_fuzz};
use kani::{doctor, merge_proofs, run_kani};
use progress::{dim, elapsed, green, red, yellow};
use report::{Entry, failing, merge, print_report, split_marked, write_json};

const USAGE: &str = "usage: cargo gentzen [-v] [--by TACTICS] [--timeout SECS] [--fuzz-time SECS] [--json FILE] [FILTER]
       cargo gentzen doctor
       cargo gentzen certs

  Checks every #[gentzen::theorem] and prints one report: proved, checked, sampled or refuted.
  Writes a cert per passing theorem to target/gentzen/certs, binding it to the code it holds for.

  --by TACTICS     only theorems whose `by = ..` is one of these, comma-separated,
                   e.g. `--by decide,exhaust,plausible` (no solver) or `--by bv_decide,induction` (Kani proofs)
  --timeout SECS   Kani limit per proof, default 300; 0 = none. Timed out = inconclusive
  --fuzz-time SECS how long each `fuzz` theorem fuzzes (cargo-bolero), default 10
  --json FILE      also write every row to FILE as JSON, for CI
  -v, --verbose    show each theorem's doc, time and evidence, and the cert and test summaries
  FILTER           only theorems whose name contains it, e.g. `alpenglow` or `package/module::fn`
  doctor           check that Kani (bv_decide, induction) and cargo-bolero (fuzz) can run here
  certs            check every cert against the code now, proving nothing: valid, stale or broken";

const DEFAULT_TIMEOUT_SECS: u64 = 300;

const DEFAULT_FUZZ_SECS: u64 = 10;

/// Tactics whose theorems are Kani proofs; must match the macro's `kani::proof` tactics.
const KANI_TACTICS: [&str; 3] = ["bv_decide", "induction", "contract"];

fn main() -> ExitCode {
    // cargo invokes subcommands as `cargo-gentzen gentzen <args>`.
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|arg| arg == "gentzen") {
        args.remove(0);
    }
    let (Some(timeout), Some(by), Some(fuzz_time), Some(json)) = (
        take_option(&mut args, "--timeout"),
        take_option(&mut args, "--by"),
        take_option(&mut args, "--fuzz-time"),
        take_option(&mut args, "--json"),
    ) else {
        eprintln!("--timeout, --by, --fuzz-time or --json is missing its value\n\n{USAGE}");
        return ExitCode::FAILURE;
    };
    // libFuzzer's `-max_total_time` is at least a second.
    let fuzz_secs = match fuzz_time.map(|secs| secs.parse::<u64>()) {
        None => DEFAULT_FUZZ_SECS,
        Some(Ok(secs)) if secs > 0 => secs,
        Some(_) => {
            eprintln!("--fuzz-time needs a positive number of seconds\n\n{USAGE}");
            return ExitCode::FAILURE;
        }
    };
    // Kani parses the limit as u32 seconds.
    let timeout_secs = match timeout.map(|secs| secs.parse::<u32>()) {
        None => DEFAULT_TIMEOUT_SECS,
        Some(Ok(secs)) => secs.into(),
        Some(Err(_)) => {
            eprintln!("--timeout needs a number of seconds\n\n{USAGE}");
            return ExitCode::FAILURE;
        }
    };
    let by: Option<BTreeSet<String>> = by.map(|tactics| {
        let tactics = tactics.split(',').map(str::trim);
        tactics
            .filter(|t| !t.is_empty())
            .map(str::to_owned)
            .collect()
    });
    if by.as_ref().is_some_and(BTreeSet::is_empty) {
        eprintln!("--by needs a tactic, e.g. `--by decide,plausible`\n\n{USAGE}");
        return ExitCode::FAILURE;
    }
    let before = args.len();
    args.retain(|arg| arg != "-v" && arg != "--verbose");
    let verbose = args.len() < before;
    if args
        .iter()
        .any(|arg| arg.starts_with('-') && arg != "-h" && arg != "--help")
    {
        eprintln!("{USAGE}");
        return ExitCode::FAILURE;
    }
    match args.as_slice() {
        [help] if help == "-h" || help == "--help" => {
            println!("{USAGE}");
            return ExitCode::SUCCESS;
        }
        [command] if command == "doctor" && by.is_none() => return doctor(),
        [command] if command == "certs" && by.is_none() => return cert::check_certs(),
        [] | [_] => {}
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::FAILURE;
        }
    }
    let filter = args.first().map(String::as_str);
    // The whole run, build included: what the report's runtime shows.
    let started = Instant::now();

    let (mut report, mut docs) = (BTreeMap::new(), BTreeMap::new());
    let Some(mut packages) = theorem_packages() else {
        return ExitCode::FAILURE;
    };
    // A report name `package/module::fn` selects that package, then filters within it.
    let within = match filter.and_then(|filter| filter.split_once('/')) {
        Some((package, rest)) => {
            packages.retain(|known| known == package);
            Some(rest).filter(|rest| !rest.is_empty())
        }
        None => filter,
    };
    let Some(selected) = select(&packages, within, by.as_ref()) else {
        return ExitCode::FAILURE;
    };
    let tests: Vec<&str> = selected
        .values()
        .flatten()
        .map(|(test, _)| test.as_str())
        .collect();
    // A `--by` or filter that selects nothing is a typo, not a pass.
    if tests.is_empty() && (by.is_some() || filter.is_some()) {
        let by = by.map(|by| format!("--by {} ", Vec::from_iter(by).join(",")));
        let what = format!("{}{}", by.unwrap_or_default(), filter.unwrap_or_default());
        println!("  {} no theorem matches `{}`", red("✗"), what.trim());
        return ExitCode::FAILURE;
    }
    // With no selection Kani runs every proof, hand-written ones too; else only the chosen
    // theorems.
    let harnesses = (by.is_some() || filter.is_some()).then(|| {
        let proved_by_kani = |names: &Vec<(String, String)>| {
            let names = names
                .iter()
                .filter(|(_, tactic)| KANI_TACTICS.contains(&tactic.as_str()));
            names.map(|(test, _)| test.clone()).collect::<Vec<_>>()
        };
        let by_package = selected
            .iter()
            .map(|(package, names)| (package.clone(), proved_by_kani(names)));
        by_package.collect::<BTreeMap<_, _>>()
    });
    let wants_kani = harnesses
        .as_ref()
        .is_none_or(|h| h.values().any(|names| !names.is_empty()));
    // Asking for Kani theorems by `--by` or name makes a missing Kani an error.
    let required = harnesses.is_some();
    // Kani builds into its own `target/kani`, so it proves while `cargo test` samples; its
    // verdicts merge after the tests', which they replace.
    let (tests_ok, kani) = std::thread::scope(|scope| {
        let kani = wants_kani.then(|| {
            scope.spawn(|| run_kani(&packages, harnesses.as_ref(), timeout_secs, required))
        });
        let tests_ok = run_tests(&packages, &tests, &mut report, &mut docs, verbose);
        let kani = kani.map(|run| {
            run.join()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
        });
        (tests_ok, kani)
    });
    let mut ok = tests_ok;
    if let Some((kani_ok, verdicts)) = kani {
        ok &= kani_ok;
        merge_proofs(&mut report, &verdicts);
    }
    // After the tests: fuzzing uses every core, and replaces their random samples.
    let fuzzed: Vec<(&str, &str)> = selected
        .iter()
        .flat_map(|(package, names)| {
            let names = names.iter().filter(|(_, tactic)| tactic == "fuzz");
            names.map(move |(test, _)| (package.as_str(), test.as_str()))
        })
        // `cargo test` already refuted these; fuzzing would only find another counterexample.
        .filter(|(package, test)| {
            let shown = split_marked(test).map(|(_, shown)| format!("{package}/{shown}"));
            shown.is_none_or(|name| report.get(&name).is_none_or(|row| !failing(&row.status)))
        })
        .collect();
    if !fuzzed.is_empty() {
        let (fuzz_ok, verdicts) = run_fuzz(&fuzzed, fuzz_secs, required);
        ok &= fuzz_ok;
        merge_fuzz(&mut report, &verdicts);
    }
    // Names are `package/module::fn`; with one package the prefix only adds noise.
    let prefix = match packages.as_slice() {
        [package] => format!("{package}/"),
        _ => String::new(),
    };
    print_report(&report, &docs, &prefix, started.elapsed(), verbose);
    if let Some(path) = &json {
        if let Err(err) = write_json(path, &report, &docs) {
            eprintln!("cannot write {path}: {err}");
            ok = false;
        }
    }
    // After the report: certs only record verdicts, and never change whether the run passed.
    cert::write_certs(&report, verbose);
    let failed = report.values().any(|entry| failing(&entry.status));
    if ok && !failed {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

/// Removes `NAME VALUE` or `NAME=VALUE` from `args`: `Some(None)` if absent, `None` if valueless.
fn take_option(args: &mut Vec<String>, name: &str) -> Option<Option<String>> {
    let prefix = format!("{name}=");
    let Some(at) = args
        .iter()
        .position(|arg| arg == name || arg.starts_with(&prefix))
    else {
        return Some(None);
    };
    let value = match args[at].strip_prefix(&prefix) {
        Some(value) => value.to_owned(),
        None if at + 1 < args.len() => args.remove(at + 1),
        None => return None,
    };
    args.remove(at);
    Some(Some(value))
}

/// Every workspace package that depends on gentzen: only those can hold theorems, and it
/// keeps Kani away from packages it cannot compile (an SVM, say).
fn theorem_packages() -> Option<Vec<String>> {
    let mut tree = Command::new("cargo");
    tree.args([
        "tree",
        "--workspace",
        "-i",
        "gentzen",
        "-e",
        "normal,dev",
        "--depth",
        "workspace",
    ]);
    tree.args(["--prefix", "none", "--format", "{p}"]);
    let out = tree
        .output()
        .inspect_err(|err| eprintln!("cannot run cargo tree: {err}"))
        .ok()?;
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !out.status.success() {
        // Not an error: nothing in this workspace uses gentzen yet.
        if stderr.contains("did not match any packages") {
            println!("  {} no package here depends on gentzen", yellow("~"));
            return Some(Vec::new());
        }
        eprintln!("cargo tree failed:\n{stderr}");
        return None;
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let names: BTreeSet<&str> = stdout
        .lines()
        .filter_map(|line| line.split_whitespace().next())
        .collect();
    Some(
        names
            .into_iter()
            .filter(|name| *name != "gentzen")
            .map(str::to_owned)
            .collect(),
    )
}

/// Each package's `(test name, tactic)` of the theorems `by` and `filter` select, listed per
/// package by name: libtest cannot select by attribute, and Kani rejects foreign harness names.
fn select(
    packages: &[String],
    filter: Option<&str>,
    by: Option<&BTreeSet<String>>,
) -> Option<BTreeMap<String, Vec<(String, String)>>> {
    let mut selected = BTreeMap::new();
    for package in packages {
        let mut list = Command::new("cargo");
        list.args([
            "test", "-q", "-p", package, "--", "--list", "--format", "terse",
        ]);
        let listed = progress::run("building theorems", &mut list, |_, _| {})?;
        if !listed.status.success() {
            println!("  {} build failed {}", red("✗"), dim(&elapsed(listed.took)));
            listed.dump();
            return None;
        }
        let tests = listed
            .stdout
            .lines()
            .filter_map(|line| line.strip_suffix(": test"));
        let chosen = tests.filter_map(|test| {
            let (tactic, shown) = split_marked(test)?;
            let wanted = by.is_none_or(|by| by.contains(tactic))
                && filter.is_none_or(|filter| shown.contains(filter));
            wanted.then(|| (test.to_owned(), tactic.to_owned()))
        });
        selected.insert(package.clone(), chosen.collect());
    }
    Some(selected)
}

/// Runs the `tests` (and no other test) with `GENTZEN_REPORT` set, then loads the verdicts
/// they recorded.
fn run_tests(
    packages: &[String],
    tests: &[&str],
    report: &mut BTreeMap<String, Entry>,
    docs: &mut BTreeMap<String, String>,
    verbose: bool,
) -> bool {
    if tests.is_empty() {
        return true;
    }
    let packages: Vec<&str> = packages
        .iter()
        .flat_map(|package| ["-p", package])
        .collect();
    let dir = std::env::temp_dir().join(format!("gentzen-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(err) = std::fs::create_dir_all(&dir) {
        progress::say_err(&format!("cannot create {}: {err}\n", dir.display()));
        return false;
    }
    // shortcut: every name goes on one command line; batch if Windows' 32k limit is ever hit.
    let mut cmd = Command::new("cargo");
    cmd.args(["test", "-q", "--no-fail-fast"])
        .args(&packages)
        // `--format pretty` overrides the `--quiet` cargo forwards, so libtest prints one
        // `test <name> ... <result>` line per finished theorem for the spinner to show.
        .args(["--", "--exact", "--format", "pretty"]);
    cmd.args(tests).env("GENTZEN_REPORT", &dir);
    let total = tests.len();
    let mut done = 0;
    let checking = progress::run("checking theorems", &mut cmd, |line, ticker| {
        let Some((name, _)) = line
            .strip_prefix("test ")
            .and_then(|rest| rest.split_once(" ... "))
        else {
            return;
        };
        done += 1;
        let shown = split_marked(name).map_or_else(|| name.to_owned(), |(_, shown)| shown);
        ticker.set(&format!("checking theorems {done}/{total} · {shown}"));
    });
    let Some(output) = checking else {
        return false;
    };
    let ran = format!("{} theorems", tests.len());
    if output.status.success() {
        // The report counts them anyway.
        if verbose {
            progress::say(&format!(
                "  {} {ran} {}",
                green("✓"),
                dim(&elapsed(output.took))
            ));
        }
    } else {
        progress::say(&format!(
            "  {} {ran}, some failed {}",
            red("✗"),
            dim(&elapsed(output.took))
        ));
    }
    let recorded = match std::fs::read_to_string(dir.join("verdicts.tsv")) {
        Ok(text) => text,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => String::new(),
        Err(err) => {
            progress::say_err(&format!("cannot read recorded verdicts: {err}\n"));
            output.dump();
            return false;
        }
    };
    let mut uses = BTreeMap::new();
    for line in recorded.lines() {
        // `status \t name \t tactic \t detail`, as gentzen-core's `write` records it.
        let mut fields = line.splitn(4, '\t');
        if let (Some(status), Some(name), Some(tactic), Some(detail)) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        {
            match status {
                "doc" => drop(docs.insert(name.to_owned(), detail.to_owned())),
                "uses" => drop(uses.insert(name.to_owned(), detail.to_owned())),
                // Follows the verdict it times; a name recorded twice adds both.
                "time" => {
                    let secs = detail.parse().ok();
                    let took = secs.and_then(|secs| Duration::try_from_secs_f64(secs).ok());
                    if let (Some(took), Some(entry)) = (took, report.get_mut(name)) {
                        entry.took = Some(entry.took.unwrap_or_default() + took);
                    }
                }
                _ => merge(report, name, status, tactic, detail),
            }
        } else {
            // Only a gentzen-core with another verdict format writes fewer fields.
            progress::say(&format!(
                "  {} unreadable verdicts: update gentzen and cargo-gentzen together",
                red("✗")
            ));
            output.dump();
            return false;
        }
    }
    // `uses` lines come before the verdicts they belong to.
    // An `Inductive`'s rows are `name: theorem`; its `uses` covers each.
    for (name, contracts) in uses {
        let theorem = format!("{name}: ");
        let rows = report.iter_mut();
        for (_, entry) in rows.filter(|(row, _)| **row == name || row.starts_with(&theorem)) {
            entry.uses.clone_from(&contracts);
        }
    }
    // The report explains refutations; the raw output a crash (a test with no result line) or
    // an `error`, whose panic location only the output holds.
    let explained = done == total
        && report.values().any(|entry| failing(&entry.status))
        && report.values().all(|entry| entry.status != "error");
    if !output.status.success() && (verbose || !explained) {
        output.dump();
    }
    let _ = std::fs::remove_dir_all(&dir);
    output.status.success()
}
