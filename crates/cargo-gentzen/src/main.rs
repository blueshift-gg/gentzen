//! `cargo gentzen`: runs every tactic and prints one report of what is proved, checked, sampled
//! or refuted.

mod progress;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

use progress::{blue, bold, cyan, dim, elapsed, green, magenta, red, yellow};

const USAGE: &str = "usage: cargo gentzen [--by TACTICS] [--timeout SECS] [FILTER]
       cargo gentzen doctor

  Checks every #[gentzen::theorem] and prints one report: proved, checked, sampled or refuted.

  --by TACTICS     only theorems whose `by = ..` is one of these, comma-separated,
                   e.g. `--by decide,plausible` (no solver) or `--by bv_decide,induction` (Kani proofs)
  --timeout SECS   Kani limit per proof, default 300; 0 = none. Timed out = inconclusive
  FILTER           only theorems whose name contains it, e.g. `alpenglow` or `package/module::fn`
  doctor           check that Kani, which proves bv_decide and induction theorems, can run here";

const DEFAULT_TIMEOUT_SECS: u64 = 300;

/// Must match the `kani::cover!` message in `Forall::by` and `Inductive::by`.
const KANI_COVER: &str = "assume admits at least one input";
/// `#[gentzen::theorem]` names its generated test with this prefix so only theorems run.
/// Must match `gentzen-macros`; stripped from every name shown.
const THEOREM_MARKER: &str = "__gentzen_theorem_";

/// A gentzen theorem whose Kani proof never reached its tactic's cover.
const NO_TACTIC_RAN: &str = "no `forall(..).by(..)` or `inductive(..).by(..)` ran in this proof";
const KANI_INSTALL: &str = "cargo install --locked kani-verifier && cargo kani setup";
/// Kani proof rows; like every passing row, they name what they trust.
const KANI_PROOF: &str = "a hand-written Kani proof; trusts Kani and CBMC";
const BV_DECIDE_PROOF: &str = "all inputs (Kani); trusts Kani and CBMC";
const CONTRACT_PROOF: &str =
    "every input meeting `requires` meets `ensures` (Kani); trusts Kani and CBMC";
const INDUCTION_PROOF: &str = "every reachable state, by induction (Kani); trusts Kani, CBMC and the `Arbitrary` of state and action";
/// Must match gentzen-induction's assertions; any other failed check is a panic.
const NO_THEOREM: &str = "states no theorem";
const AT_INIT: &str = "fails at init";
const NOT_INDUCTIVE: &str = "is not inductive";
/// How to see the input of a refuted Kani proof.
const PLAYBACK: &str = "rerun `cargo kani --tests --harness <name> -Z function-contracts -Z stubbing -Z concrete-playback --concrete-playback=print` for the input";
/// Tactics whose theorems are Kani proofs; must match the macro's `kani::proof` tactics.
const KANI_TACTICS: [&str; 3] = ["bv_decide", "induction", "contract"];

/// One theorem's verdict. Statuses are the strings gentzen-core's `report.rs` records.
#[derive(Debug)]
struct Entry {
    status: String,
    /// What reached the verdict: `decide`, `plausible`, `bv_decide`, `kani` for a hand-written
    /// proof, or empty for `sorry` and errors outside a tactic.
    tactic: String,
    detail: String,
    /// Recorded more than once (same test name in several binaries, or several `forall` in one test).
    ambiguous: bool,
    /// Contracts the theorem's Kani proof uses in place of their fns (`uses = ..`).
    uses: String,
}

/// Must match gentzen-core's `failing`, plus `vacuous`, which only Kani reports.
fn failing(status: &str) -> bool {
    matches!(
        status,
        "refuted" | "inconclusive" | "unreachable" | "vacuous" | "error"
    )
}

/// Failures outrank everything; evidence outranks proof, so merging never overstates.
fn rank(status: &str) -> u8 {
    match status {
        "proved" => 0,
        "checked" => 1,
        status if failing(status) => 3,
        _ => 2,
    }
}

/// Keeps the weakest verdict when a name is recorded twice.
fn merge(
    report: &mut BTreeMap<String, Entry>,
    name: &str,
    status: &str,
    tactic: &str,
    detail: &str,
) {
    let entry = Entry {
        status: status.to_owned(),
        tactic: tactic.to_owned(),
        detail: detail.to_owned(),
        ambiguous: false,
        uses: String::new(),
    };
    match report.get_mut(name) {
        None => {
            report.insert(name.to_owned(), entry);
        }
        Some(existing) => {
            existing.ambiguous = true;
            if rank(status) >= rank(&existing.status) {
                *existing = Entry {
                    ambiguous: true,
                    ..entry
                };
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
    let (Some(timeout), Some(by)) = (
        take_option(&mut args, "--timeout"),
        take_option(&mut args, "--by"),
    ) else {
        eprintln!("--timeout or --by is missing its value\n\n{USAGE}");
        return ExitCode::FAILURE;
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
        [] | [_] => {}
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::FAILURE;
        }
    }
    let filter = args.first().map(String::as_str);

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
    let mut ok = run_tests(&packages, &tests, &mut report, &mut docs);
    // With no selection Kani runs every proof, hand-written ones too; else only the chosen theorems.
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
    if harnesses
        .as_ref()
        .is_none_or(|h| h.values().any(|names| !names.is_empty()))
    {
        // Asking for Kani theorems by `--by` or name makes a missing Kani an error.
        let required = harnesses.is_some();
        ok &= run_kani(
            &packages,
            harnesses.as_ref(),
            timeout_secs,
            &mut report,
            required,
        );
    }
    // Names are `package/module::fn`; with one package the prefix only adds noise.
    let prefix = match packages.as_slice() {
        [package] => format!("{package}/"),
        _ => String::new(),
    };
    print_report(&report, &docs, &prefix);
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
        eprintln!("cannot create {}: {err}", dir.display());
        return false;
    }
    // shortcut: every name goes on one command line; batch if Windows' 32k limit is ever hit.
    let mut cmd = Command::new("cargo");
    cmd.args(["test", "-q", "--no-fail-fast"])
        .args(&packages)
        .args(["--", "--exact"]);
    cmd.args(tests).env("GENTZEN_REPORT", &dir);
    let Some(output) = progress::run("checking theorems", &mut cmd, |_, _| {}) else {
        return false;
    };
    let ran = format!("{} theorems", tests.len());
    if output.status.success() {
        println!("  {} {ran} {}", green("✓"), dim(&elapsed(output.took)));
    } else {
        println!(
            "  {} {ran}, some failed {}",
            red("✗"),
            dim(&elapsed(output.took))
        );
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
                _ => merge(report, name, status, tactic, detail),
            }
        } else {
            // Only a gentzen-core with another verdict format writes fewer fields.
            println!(
                "  {} unreadable verdicts: update gentzen and cargo-gentzen together",
                red("✗")
            );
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
    let _ = std::fs::remove_dir_all(&dir);
    output.status.success()
}

/// Runs `cargo kani --tests` per package, naming results `package/module::fn` like `cargo test`
/// does; `harnesses` lists each package's proofs to run, `None` all of them.
fn run_kani(
    packages: &[String],
    harnesses: Option<&BTreeMap<String, Vec<String>>>,
    timeout_secs: u64,
    report: &mut BTreeMap<String, Entry>,
    required: bool,
) -> bool {
    if kani_version().is_none() {
        let (mark, verb) = if required {
            (red("✗"), "cannot prove bv_decide or induction theorems")
        } else {
            (yellow("~"), "skipped Kani")
        };
        println!("  {mark} {verb}: Kani is not installed ({KANI_INSTALL})");
        return !required;
    }
    let mut ok = true;
    for package in packages {
        let names = harnesses.map(|h| h.get(package).map_or(&[][..], Vec::as_slice));
        if names.is_some_and(<[String]>::is_empty) {
            continue;
        }
        // Live lines name the package only when there is more than one.
        let shown_package = if packages.len() > 1 {
            format!("{package}/")
        } else {
            String::new()
        };
        ok &= run_kani_package(package, &shown_package, names, timeout_secs, report);
    }
    ok
}

/// One package's Kani run; `false` if Kani itself failed.
fn run_kani_package(
    package: &str,
    shown_package: &str,
    harnesses: Option<&[String]>,
    timeout_secs: u64,
    report: &mut BTreeMap<String, Entry>,
) -> bool {
    let mut cmd = Command::new("cargo");
    // Contracts and `uses` (stub_verified) need these; they change nothing for other proofs.
    cmd.args(["kani", "--tests", "-p", package]);
    cmd.args(["-Z", "function-contracts", "-Z", "stubbing"]);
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
    let output = progress::run("building for Kani", &mut cmd, |line, ticker| {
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
        return false;
    };
    let (stdout, stderr) = (&output.stdout, &output.stderr);
    let results = parse_kani(stdout);
    for (name, tactic, status, detail) in &results {
        merge_kani(report, &format!("{package}/{name}"), status, tactic, detail);
    }
    // A non-zero exit is explained only by a harness that failed; anything else is a tool error.
    if !output.status.success() && !results.iter().any(|(_, _, status, _)| failing(status)) {
        println!(
            "  {} cargo kani failed for {package} {}",
            red("✗"),
            dim(&elapsed(output.took))
        );
        output.dump();
        if stdout.contains("duplicate lang item")
            || stderr.contains("duplicate lang item")
            || stderr.contains("build-std")
        {
            eprintln!(
                "hint: a parent .cargo/config.toml likely sets `[unstable] build-std`; run `cargo gentzen doctor`"
            );
        }
        return false;
    }
    true
}

/// Kani's proof replaces `cargo test`'s sample of the same theorem, and nothing else.
fn merge_kani(
    report: &mut BTreeMap<String, Entry>,
    name: &str,
    status: &str,
    tactic: &str,
    detail: &str,
) {
    // An `Inductive`'s theorems are rows `name: theorem`; one induction proof covers all of them.
    let theorem = format!("{name}: ");
    let induction = tactic == "induction";
    let mut rows = report
        .iter_mut()
        .filter(|(row, _)| *row == name || (induction && row.starts_with(&theorem)))
        .peekable();
    if rows.peek().is_none() {
        return merge(report, name, status, tactic, detail);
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
        return merge(report, name, status, tactic, &detail);
    }
    for (_, existing) in rows {
        if !existing.ambiguous && existing.status == "sampled" {
            // A proof that assumed contracts is only as good as their own proofs.
            let detail = match existing.uses.as_str() {
                "" => detail.to_owned(),
                uses => format!("{detail}, and the contracts of {uses} (see their own rows)"),
            };
            (existing.status, existing.tactic, existing.detail) =
                (status.to_owned(), tactic.to_owned(), detail);
        }
    }
}

fn tactic_of<'a>(marked: &'a Option<(&str, String)>) -> &'a str {
    marked.as_ref().map_or("", |(tactic, _)| tactic)
}

/// A theorem's test or harness name `path::<marker><tactic>__fn` as `(tactic, path::fn)`.
fn split_marked(name: &str) -> Option<(&str, String)> {
    let (path, last) = name.rsplit_once("::").unwrap_or(("", name));
    let (tactic, theorem) = last.strip_prefix(THEOREM_MARKER)?.split_once("__")?;
    let shown = if path.is_empty() {
        theorem.to_owned()
    } else {
        format!("{path}::{theorem}")
    };
    Some((tactic, shown))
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

/// Reads Kani's per-harness results as `(harness, tactic, status, detail)`.
fn parse_kani(text: &str) -> Vec<(String, String, &'static str, String)> {
    let mut results = Vec::new();
    let (mut harness, mut status, mut vacuous, mut covered) = (None, "", false, false);
    // Failed checks, e.g. "theorem 2 is not inductive"; they explain an induction failure.
    let mut failed = Vec::new();
    for line in text.lines().map(str::trim) {
        if let Some(name) = line
            .strip_prefix("Checking harness ")
            .and_then(|rest| rest.strip_suffix("..."))
        {
            (harness, vacuous, covered) = (Some(name), false, false);
            failed.clear();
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
                results.push((shown, "induction".to_owned(), status, detail));
                continue;
            }
            let verdict = match (result.starts_with("SUCCESSFUL"), vacuous, real_failure) {
                // Every theorem's `forall(..).by(..)` or `inductive(..).by(..)` runs the cover; a hand-written proof has none.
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
                (false, _, true) => ("refuted", PLAYBACK),
                (false, _, false) => (
                    "inconclusive",
                    "Kani hit loop unwinding or an unsupported construct",
                ),
            };
            // Hand-written Kani proofs keep their own name, under the tactic `kani`.
            let (tactic, shown) = marked.unwrap_or(("kani", harness.to_owned()));
            // A refutation leads with the check Kani saw fail, e.g. an `ensures` clause.
            let detail = match (verdict.0, failed.first()) {
                ("refuted", Some(check)) => format!("{check}: {}", verdict.1),
                _ => verdict.1.to_owned(),
            };
            results.push((shown, tactic.to_owned(), verdict.0, detail));
        } else if line.starts_with("CBMC timed out")
            || line.starts_with("CBMC appears to have run out of memory")
        {
            // Kani prints these after the FAILED line of the harness that ran out of time or memory.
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
fn kani_version() -> Option<String> {
    let out = Command::new("cargo")
        .args(["kani", "--version"])
        .output()
        .ok()?;
    let version = String::from_utf8_lossy(&out.stdout);
    out.status
        .success()
        .then(|| version.lines().next().unwrap_or("kani").to_owned())
}

fn doctor() -> ExitCode {
    let kani = kani_version();
    match &kani {
        Some(version) => println!("  {} {version}", green("✓")),
        None => println!("  {} Kani missing: {KANI_INSTALL}", red("✗")),
    }
    let kani_ok = kani.is_some();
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

/// Colors `text` by how strong the evidence for `status` is.
fn by_status(status: &str, text: &str) -> String {
    match status {
        "proved" => green(text),
        "checked" => cyan(text),
        "sorry" => magenta(text),
        status if failing(status) => red(text),
        // Evidence, not proof: neither green nor a warning.
        _ => blue(text),
    }
}

/// One heading per theorem fn (with its description from `docs`), its properties below it.
fn print_report(report: &BTreeMap<String, Entry>, docs: &BTreeMap<String, String>, prefix: &str) {
    println!("\n{}", bold("gentzen report"));
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    // `.run()` rows are `<theorem fn>: <property>`; `forall` and Kani rows are the fn alone.
    let mut theorems: BTreeMap<&str, Vec<(Option<&str>, &Entry)>> = BTreeMap::new();
    for (name, entry) in report {
        let (theorem, property) = name
            .split_once(": ")
            .map_or((name.as_str(), None), |(t, p)| (t, Some(p)));
        theorems.entry(theorem).or_default().push((property, entry));
    }
    for (theorem, rows) in theorems {
        let doc = docs
            .get(theorem)
            .map(|doc| dim(&format!(" — {doc}")))
            .unwrap_or_default();
        println!("  {}{doc}", theorem.strip_prefix(prefix).unwrap_or(theorem));
        for (property, entry) in rows {
            print_row(property, entry);
            *counts.entry(&entry.status).or_default() += 1;
        }
    }
    let summary: Vec<_> = counts
        .iter()
        .map(|(status, n)| by_status(status, &format!("{n} {status}")))
        .collect();
    println!(
        "  {}",
        if summary.is_empty() {
            "no theorems found".to_owned()
        } else {
            summary.join(&dim(" · "))
        }
    );
}

fn print_row(property: Option<&str>, entry: &Entry) {
    let symbol = match entry.status.as_str() {
        "proved" | "checked" => "✓",
        "sorry" => "?",
        status if failing(status) => "✗",
        _ => "~",
    };
    let note = if entry.ambiguous {
        "; name recorded more than once, weakest verdict shown"
    } else {
        ""
    };
    let status = by_status(&entry.status, &format!("{symbol} {:<12}", entry.status));
    let tactic = bold(&format!("{:<10}", entry.tactic));
    let detail = format!("{}{note}", entry.detail);
    match property {
        Some(property) => println!(
            "    {status} {tactic} {property}  {}",
            dim(&format!("({detail})"))
        ),
        None => println!("    {status} {tactic} {}", dim(&detail)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_kani_results() {
        let out = "Checking harness __gentzen_theorem_bv_decide__proved_one...\n\
                   \t - Status: SATISFIED\n\t - Description: \"assume admits at least one input\"\n\
                   VERIFICATION:- SUCCESSFUL\n\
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
            .map(|(name, tactic, status, _)| (name.as_str(), tactic.as_str(), *status))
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
        assert!(results[10].3.contains("timed out"));
    }

    #[test]
    fn kani_upgrades_only_an_unambiguous_sample() {
        let mut report = BTreeMap::new();
        merge(&mut report, "sampled", "sampled", "", "");
        merge(&mut report, "twice", "sampled", "", "");
        merge(&mut report, "twice", "sampled", "", "");
        merge(&mut report, "refuted", "refuted", "", "");
        merge(&mut report, "inductive: a", "sampled", "", "");
        merge(&mut report, "inductive: b", "sampled", "", "");
        for name in ["sampled", "twice", "refuted"] {
            merge_kani(&mut report, name, "proved", "bv_decide", "kani");
        }
        // One induction proof covers every theorem of its `Inductive`.
        merge_kani(&mut report, "inductive", "proved", "induction", "kani");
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
