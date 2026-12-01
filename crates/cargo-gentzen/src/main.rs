//! `cargo gentzen`: runs every tactic and prints one report of what is proved, sampled or refuted.

mod progress;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use progress::{bold, cyan, dim, elapsed, green, red, yellow};

const USAGE: &str = "usage: cargo gentzen [test | prove | doctor] [--timeout SECS] [filter]

  (none)   cargo test tactics, then Kani proofs, merged into one report
  test     only cargo test tactics (decide, plausible)
  prove    only Kani proofs (bv_decide); a quick test build reads their descriptions
  doctor   check that Kani can run here

  --timeout SECS   per-proof Kani limit, default 300; 0 = none. Timed-out proofs are inconclusive";

const DEFAULT_TIMEOUT_SECS: u64 = 300;

/// Must match the `kani::cover!` message in gentzen-core's `Forall::by`.
const KANI_COVER: &str = "assume admits at least one input";
/// `#[gentzen::theorem]` names its generated test with this prefix so only theorems run.
/// Must match `gentzen-macros`; stripped from every name shown.
const THEOREM_MARKER: &str = "__gentzen_theorem_";

/// A gentzen theorem whose Kani proof never reached `forall(..).by(..)`.
const NO_FORALL: &str = "bv_decide: no `forall(..).by(..)` ran in this proof";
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
    let entry = Entry {
        status: status.to_owned(),
        detail: detail.to_owned(),
        ambiguous: false,
    };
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
    if let Some(at) = args
        .iter()
        .position(|arg| arg == "--timeout" || arg.starts_with("--timeout="))
    {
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
    if args
        .iter()
        .any(|arg| arg.starts_with('-') && arg != "-h" && arg != "--help")
    {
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

    let (mut report, mut docs) = (BTreeMap::new(), BTreeMap::new());
    let Some(mut packages) = theorem_packages() else {
        return ExitCode::FAILURE;
    };
    // A report name `package/module::fn` selects that package, then filters within it.
    let filter = match filter.and_then(|filter| filter.split_once('/')) {
        Some((package, rest)) => {
            packages.retain(|known| known == package);
            Some(rest).filter(|rest| !rest.is_empty())
        }
        None => filter,
    };
    let mut ok = true;
    if !packages.is_empty() {
        // `prove` still runs the theorems' tests, but only to collect their descriptions.
        // Descriptions are best effort: a failed describe run must not fail `prove`.
        let tested = run_tests(&packages, filter, &mut report, &mut docs, mode == "prove");
        ok &= tested || mode == "prove";
    }
    if mode != "test" && !packages.is_empty() {
        ok &= run_kani(
            &packages,
            filter,
            timeout_secs,
            &mut report,
            mode == "prove",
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

/// Runs every `#[gentzen::theorem]` (and no other test) with `GENTZEN_REPORT` set, then loads
/// the verdicts they recorded. libtest cannot select by attribute, so it lists names first.
fn run_tests(
    packages: &[String],
    filter: Option<&str>,
    report: &mut BTreeMap<String, Entry>,
    docs: &mut BTreeMap<String, String>,
    describe: bool,
) -> bool {
    let packages: Vec<&str> = packages
        .iter()
        .flat_map(|package| ["-p", package])
        .collect();
    let mut list = Command::new("cargo");
    list.args(["test", "-q"])
        .args(&packages)
        .args(["--", "--list", "--format", "terse"]);
    let Some(listed) = progress::run("building theorems", &mut list, |_, _| {}) else {
        return false;
    };
    if !listed.status.success() && describe {
        return false;
    }
    if !listed.status.success() {
        println!("  {} build failed {}", red("✗"), dim(&elapsed(listed.took)));
        listed.dump();
        return false;
    }
    let theorems: Vec<&str> = listed
        .stdout
        .lines()
        .filter_map(|line| line.strip_suffix(": test"))
        .filter(|name| {
            name.contains(THEOREM_MARKER)
                && filter.is_none_or(|filter| shown(name).contains(filter))
        })
        .collect();
    if theorems.is_empty() {
        return true;
    }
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
    cmd.args(&theorems).env("GENTZEN_REPORT", &dir);
    if describe {
        cmd.env("GENTZEN_DESCRIBE", "1");
    } else {
        cmd.env_remove("GENTZEN_DESCRIBE");
    }
    let label = if describe {
        "reading descriptions"
    } else {
        "checking theorems"
    };
    let Some(output) = progress::run(label, &mut cmd, |_, _| {}) else {
        return false;
    };
    let ran = format!("{} theorems", theorems.len());
    // A describe run checks nothing, so it reports nothing.
    if !describe {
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
        if let (Some(status), Some(name), Some(detail)) =
            (fields.next(), fields.next(), fields.next())
        {
            if status == "doc" {
                docs.insert(name.to_owned(), detail.to_owned());
                continue;
            }
            merge(report, name, status, detail);
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
    output.status.success()
}

/// Runs `cargo kani --tests` once per package, so every result is named `package/module::fn`
/// like the `cargo test` verdicts; a proof upgrades only an unambiguous `sampled` verdict.
fn run_kani(
    packages: &[String],
    filter: Option<&str>,
    timeout_secs: u64,
    report: &mut BTreeMap<String, Entry>,
    required: bool,
) -> bool {
    let installed = Command::new("cargo")
        .args(["kani", "--version"])
        .output()
        .is_ok_and(|out| out.status.success());
    if !installed {
        println!(
            "  {} skipped Kani: not installed ({KANI_INSTALL})",
            yellow("~")
        );
        return !required;
    }
    let (mut ok, mut matched) = (true, false);
    for package in packages {
        // Live lines name the package only when there is more than one.
        let shown_package = if packages.len() > 1 {
            format!("{package}/")
        } else {
            String::new()
        };
        match run_kani_package(package, &shown_package, filter, timeout_secs, report) {
            Some(found) => matched |= found,
            None => ok = false,
        }
    }
    if filter.is_some() && !matched && ok {
        println!(
            "  {} no Kani proof matches `{}`",
            yellow("~"),
            filter.unwrap_or_default()
        );
        return !required;
    }
    ok
}

/// One package's Kani run: `Some(matched any harness)`, or `None` if Kani itself failed.
fn run_kani_package(
    package: &str,
    shown_package: &str,
    filter: Option<&str>,
    timeout_secs: u64,
    report: &mut BTreeMap<String, Entry>,
) -> Option<bool> {
    let mut cmd = Command::new("cargo");
    cmd.args(["kani", "--tests", "-p", package]);
    if timeout_secs > 0 {
        // Kani 0.68 keeps `--harness-timeout` behind its unstable-options gate.
        cmd.args([
            "-Z",
            "unstable-options",
            "--harness-timeout",
            &format!("{timeout_secs}s"),
        ]);
    }
    if let Some(filter) = filter {
        // The filter matches names as the report shows them; Kani sees the marked harness name.
        let marked = filter
            .rsplit_once("::")
            .map(|(path, last)| format!("{path}::{THEOREM_MARKER}{last}"));
        cmd.args(["--harness", marked.as_deref().unwrap_or(filter)]);
    }
    // Collects one harness's lines so the live verdict comes from the same `parse_kani` as the report.
    let (mut block, mut started) = (String::new(), Instant::now());
    let output = progress::run("building for Kani", &mut cmd, |line, ticker| {
        if let Some(name) = line
            .trim()
            .strip_prefix("Checking harness ")
            .and_then(|rest| rest.strip_suffix("..."))
        {
            ticker.set(&format!("proving {name}"));
            (block, started) = (String::new(), Instant::now());
        }
        block.push_str(line);
        block.push('\n');
        if line.trim().starts_with("VERIFICATION:- ") {
            for (name, status, _) in parse_kani(&block) {
                let mark = if status == "proved" { "✓" } else { "✗" };
                let took = dim(&elapsed(started.elapsed()));
                ticker.line(&format!(
                    "  {} {shown_package}{name} {took}",
                    by_status(status, mark)
                ));
            }
            ticker.set("finishing Kani");
        }
    });
    let output = output?;
    let (stdout, stderr) = (&output.stdout, &output.stderr);
    if stderr.contains("Failed to match the following harness") {
        return Some(false);
    }
    let results = parse_kani(stdout);
    for (name, status, detail) in &results {
        merge_kani(report, &format!("{package}/{name}"), status, detail);
    }
    // A non-zero exit is explained only by a harness that failed; anything else is a tool error.
    if !output.status.success() && !results.iter().any(|(_, status, _)| failing(status)) {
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
        return None;
    }
    Some(true)
}

/// Kani's proof replaces `cargo test`'s sample of the same theorem, and nothing else.
fn merge_kani(report: &mut BTreeMap<String, Entry>, name: &str, status: &str, detail: &str) {
    match report.get_mut(name) {
        Some(existing) if status == "proved" => {
            if !existing.ambiguous && existing.status == "sampled" {
                (existing.status, existing.detail) = (status.to_owned(), detail.to_owned());
            }
        }
        _ => merge(report, name, status, detail),
    }
}

/// A theorem's test or harness name as the report shows it: the marker on the fn removed.
fn shown(name: &str) -> String {
    let (path, last) = name
        .rsplit_once("::")
        .map_or(("", name), |(path, last)| (path, last));
    let last = last.strip_prefix(THEOREM_MARKER).unwrap_or(last);
    if path.is_empty() {
        last.to_owned()
    } else {
        format!("{path}::{last}")
    }
}

/// Reads Kani's per-harness results as `(harness, status, detail)`.
fn parse_kani(text: &str) -> Vec<(String, &'static str, &'static str)> {
    let mut results = Vec::new();
    let (mut harness, mut status, mut vacuous, mut real_failure, mut covered) =
        (None, "", false, false, false);
    for line in text.lines().map(str::trim) {
        if let Some(name) = line
            .strip_prefix("Checking harness ")
            .and_then(|rest| rest.strip_suffix("..."))
        {
            (harness, vacuous, real_failure, covered) = (Some(name), false, false, false);
        } else if let Some(check) = line.strip_prefix("- Status: ") {
            status = check;
        } else if line.contains(KANI_COVER) {
            covered = true;
            // Kani reports UNREACHABLE (or UNSATISFIABLE) when `assume` excludes every input.
            vacuous |= status != "SATISFIED";
        } else if line.starts_with("Failed Checks:")
            && !line.contains("unwinding assertion")
            && !line.contains("unsupported")
        {
            real_failure = true;
        } else if let Some(result) = line.strip_prefix("VERIFICATION:- ") {
            let Some(harness) = harness.take() else {
                continue;
            };
            let theorem = harness.contains(THEOREM_MARKER);
            let verdict = match (result.starts_with("SUCCESSFUL"), vacuous, real_failure) {
                // Every theorem's `forall(..).by(..)` runs the cover; a hand-written proof has none.
                (true, _, _) if !covered && theorem => ("error", NO_FORALL),
                (true, _, _) if !covered => ("proved", "Kani proof"),
                (true, false, _) => ("proved", "bv_decide: all inputs (Kani)"),
                (true, true, _) => ("vacuous", "bv_decide: `assume` excludes every input"),
                (false, _, true) => (
                    "refuted",
                    "bv_decide: rerun `cargo kani --tests --harness <name> -Z concrete-playback --concrete-playback=print` for the input",
                ),
                (false, _, false) => (
                    "inconclusive",
                    "bv_decide: Kani hit loop unwinding or an unsupported construct",
                ),
            };
            results.push((shown(harness), verdict.0, verdict.1));
        } else if line.starts_with("CBMC timed out")
            || line.starts_with("CBMC appears to have run out of memory")
        {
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
            println!(
                "  {} {}",
                green("✓"),
                String::from_utf8_lossy(&out.stdout)
                    .lines()
                    .next()
                    .unwrap_or("kani")
            )
        }
        _ => println!("  {} Kani missing: {KANI_INSTALL}", red("✗")),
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

/// Colors `text` by how strong the evidence for `status` is.
fn by_status(status: &str, text: &str) -> String {
    match status {
        "proved" => green(text),
        "sorry" => cyan(text),
        status if failing(status) => red(text),
        _ => yellow(text),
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
        "proved" => "✓",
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
    let detail = format!("{}{note}", entry.detail);
    match property {
        Some(property) => println!("    {status} {property}  {}", dim(&format!("({detail})"))),
        None => println!("    {status} {}", dim(&detail)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_kani_results() {
        let out = "Checking harness __gentzen_theorem_proved_one...\n\
                   \t - Status: SATISFIED\n\t - Description: \"assume admits at least one input\"\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Checking harness vacuous_one...\n\
                   \t - Status: UNREACHABLE\n\t - Description: \"assume admits at least one input\"\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Checking harness __gentzen_theorem_empty_one...\n\
                   VERIFICATION:- SUCCESSFUL\n\
                   Checking harness hand_written...\n\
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
        let statuses: Vec<_> = results
            .iter()
            .map(|(name, status, _)| (name.as_str(), *status))
            .collect();
        let expected = [
            ("proved_one", "proved"),
            ("vacuous_one", "vacuous"),
            ("empty_one", "error"),
            ("hand_written", "proved"),
            ("broken_one", "refuted"),
            ("unwound_one", "inconclusive"),
            ("slow_one", "inconclusive"),
        ];
        assert_eq!(statuses, expected);
        assert!(results[6].2.contains("timed out"));
    }

    #[test]
    fn kani_upgrades_only_an_unambiguous_sample() {
        let mut report = BTreeMap::new();
        merge(&mut report, "sampled", "sampled", "");
        merge(&mut report, "twice", "sampled", "");
        merge(&mut report, "twice", "sampled", "");
        merge(&mut report, "refuted", "refuted", "");
        for name in ["sampled", "twice", "refuted"] {
            merge_kani(&mut report, name, "proved", "kani");
        }
        let statuses: Vec<_> = report
            .iter()
            .map(|(name, entry)| (name.as_str(), entry.status.as_str()))
            .collect();
        assert_eq!(
            statuses,
            [
                ("refuted", "refuted"),
                ("sampled", "proved"),
                ("twice", "sampled")
            ]
        );
    }
}
