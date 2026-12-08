//! Merging verdicts per theorem and printing the report.

use std::{collections::BTreeMap, time::Duration};

use crate::progress::{blue, bold, cyan, dim, elapsed, green, magenta, red};

/// `#[gentzen::theorem]` names its generated test with this prefix so only theorems run.
/// Must match `gentzen-macros`; stripped from every name shown.
const THEOREM_MARKER: &str = "__gentzen_theorem_";

/// One theorem's verdict. Statuses are the strings gentzen-core's `report.rs` records.
#[derive(Debug)]
pub(crate) struct Entry {
    pub(crate) status: String,
    /// What reached the verdict: `decide`, `plausible`, `bv_decide`, `kani` for a hand-written
    /// proof, or empty for `sorry` and errors outside a tactic.
    pub(crate) tactic: String,
    pub(crate) detail: String,
    /// Recorded more than once (same test name in several binaries, or several `forall` in one
    /// test).
    pub(crate) ambiguous: bool,
    /// Contracts the theorem's Kani proof uses in place of their fns (`uses = ..`).
    pub(crate) uses: String,
    /// How long reaching the verdict took: the tactic's run under `cargo test`, or Kani's
    /// verification time; `None` if neither recorded one.
    pub(crate) took: Option<Duration>,
}

/// Must match gentzen-core's `failing`, plus `vacuous`, which only Kani reports.
pub(crate) fn failing(status: &str) -> bool {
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
pub(crate) fn merge(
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
        took: None,
    };
    match report.get_mut(name) {
        None => {
            report.insert(name.to_owned(), entry);
        }
        Some(existing) => {
            existing.ambiguous = true;
            if rank(status) >= rank(&existing.status) {
                // Recorded twice, the name took as long as both runs together.
                *existing = Entry {
                    ambiguous: true,
                    took: existing.took,
                    ..entry
                };
            }
        }
    }
}

pub(crate) fn tactic_of<'a>(marked: &'a Option<(&str, String)>) -> &'a str {
    marked.as_ref().map_or("", |(tactic, _)| tactic)
}

/// A theorem's test or harness name `path::<marker><tactic>__fn` as `(tactic, path::fn)`.
pub(crate) fn split_marked(name: &str) -> Option<(&str, String)> {
    let (path, last) = name.rsplit_once("::").unwrap_or(("", name));
    let (tactic, theorem) = last.strip_prefix(THEOREM_MARKER)?.split_once("__")?;
    let shown = if path.is_empty() {
        theorem.to_owned()
    } else {
        format!("{path}::{theorem}")
    };
    Some((tactic, shown))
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

/// Writes every row to `path` as JSON, for CI: `[{"theorem", "status", "tactic", "detail",
/// "uses", "seconds", "doc"}]`, sorted by theorem.
pub(crate) fn write_json(
    path: &str,
    report: &BTreeMap<String, Entry>,
    docs: &BTreeMap<String, String>,
) -> std::io::Result<()> {
    let rows: Vec<serde_json::Value> = report
        .iter()
        .map(|(name, entry)| {
            // A property row `fn: property` shares its fn's doc.
            let theorem = name.split_once(": ").map_or(name.as_str(), |(t, _)| t);
            serde_json::json!({
                "theorem": name,
                "status": entry.status,
                "tactic": entry.tactic,
                "detail": entry.detail,
                "uses": entry.uses,
                "seconds": entry.took.map(|took| took.as_secs_f64()),
                "doc": docs.get(theorem),
            })
        })
        .collect();
    let text = serde_json::to_string_pretty(&rows).map_err(std::io::Error::other)?;
    std::fs::write(path, text + "\n")
}

/// One line per row; `verbose` adds a heading per theorem fn with its doc, times and every
/// row's detail. Failing rows always show their detail.
pub(crate) fn print_report(
    report: &BTreeMap<String, Entry>,
    docs: &BTreeMap<String, String>,
    prefix: &str,
    took: Duration,
    verbose: bool,
) {
    println!("\n{}", bold("gentzen report"));
    if !verbose {
        // Aligned with `print_line`'s columns.
        let header = format!("    {:<12} {:<10} {:>7}  theorem", "status", "tactic", "elapsed");
        println!("{}", dim(&header));
    }
    let mut counts: BTreeMap<&str, usize> = BTreeMap::new();
    // `.run()` rows are `<theorem fn>: <property>`; `forall` and Kani rows are the fn alone.
    let mut theorems: BTreeMap<&str, Vec<(Option<&str>, &Entry)>> = BTreeMap::new();
    for (name, entry) in report {
        let (theorem, property) = name
            .split_once(": ")
            .map_or((name.as_str(), None), |(t, p)| (t, Some(p)));
        theorems.entry(theorem).or_default().push((property, entry));
    }
    let fns = theorems.len();
    for (theorem, rows) in theorems {
        let shown = theorem.strip_prefix(prefix).unwrap_or(theorem);
        if !verbose {
            // Several properties share one heading instead of repeating a long fn name.
            let grouped = rows.len() > 1;
            if grouped {
                println!("  {shown}");
            }
            for (property, entry) in rows {
                match (grouped, property) {
                    (true, Some(property)) => print_line("  ", property, entry),
                    (_, Some(property)) => print_line("", &format!("{shown}: {property}"), entry),
                    (_, None) => print_line("", shown, entry),
                }
                *counts.entry(&entry.status).or_default() += 1;
            }
            continue;
        }
        let doc = docs
            .get(theorem)
            .map(|doc| dim(&format!(" — {doc}")))
            .unwrap_or_default();
        println!("  {shown}{doc}");
        for (property, entry) in rows {
            print_row(property, entry);
            *counts.entry(&entry.status).or_default() += 1;
        }
    }
    let summary: Vec<_> = counts
        .iter()
        .map(|(status, n)| by_status(status, &format!("{n} {status}")))
        .collect();
    let summary = if summary.is_empty() {
        "no theorems found".to_owned()
    } else {
        let properties: usize = counts.values().sum();
        format!(
            "{fns} theorems, {properties} properties: {}",
            summary.join(&dim(" · "))
        )
    };
    println!("  {summary} {}", dim(&format!("in {}", elapsed(took))));
}

/// `✓ proved  tactic  time  name`, plus the detail only if it failed. Ambiguity always shows: it is
/// why a passing row gets no cert.
fn print_line(indent: &str, name: &str, entry: &Entry) {
    let mut notes = Vec::new();
    if failing(&entry.status) {
        notes.push(entry.detail.as_str());
    }
    if entry.ambiguous {
        notes.push("name recorded more than once, weakest verdict shown");
    }
    let detail = if notes.is_empty() {
        String::new()
    } else {
        format!("  {}", dim(&format!("({})", notes.join("; "))))
    };
    println!(
        "  {indent}{} {} {}  {name}{detail}",
        status_cell(&entry.status),
        bold(&format!("{:<10}", entry.tactic)),
        time_cell(entry)
    );
}

/// The symbol and status, padded before painting: color codes would count towards the width.
fn status_cell(status: &str) -> String {
    let symbol = match status {
        "proved" | "checked" => "✓",
        "sorry" => "?",
        status if failing(status) => "✗",
        _ => "~",
    };
    by_status(status, &format!("{symbol} {status:<12}"))
}

fn print_row(property: Option<&str>, entry: &Entry) {
    let note = if entry.ambiguous {
        "; name recorded more than once, weakest verdict shown"
    } else {
        ""
    };
    let status = status_cell(&entry.status);
    let tactic = bold(&format!("{:<10}", entry.tactic));
    let took = time_cell(entry);
    let detail = format!("{}{note}", entry.detail);
    match property {
        Some(property) => println!(
            "    {status} {tactic} {took}  {property}  {}",
            dim(&format!("({detail})"))
        ),
        None => println!("    {status} {tactic} {took}  {}", dim(&detail)),
    }
}

/// Padded before painting: color codes would count towards the width.
fn time_cell(entry: &Entry) -> String {
    dim(&format!("{:>7}", entry.took.map(row_time).unwrap_or_default()))
}

/// A row's time: milliseconds under a second, where most sampled theorems land.
fn row_time(took: Duration) -> String {
    if took < Duration::from_secs(1) {
        format!("{}ms", took.as_millis())
    } else {
        elapsed(took)
    }
}
