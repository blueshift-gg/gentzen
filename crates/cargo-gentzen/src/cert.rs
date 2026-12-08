//! Certificates: one JSON file per certified report row, binding its verdict to the exact code,
//! toolchain and contracts it was reached with. No witnesses yet: a valid cert says the verdict
//! still describes this code, not that a checker re-established it.

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fs, io,
    path::{Path, PathBuf},
    process::{Command, ExitCode},
};

use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use crate::{
    progress::{self, bold, dim, green, red, yellow},
    report::Entry,
};

/// Must match the flags `run_kani_package` passes: they change what a Kani proof means.
const KANI_FLAGS: [&str; 2] = ["-Z function-contracts", "-Z stubbing"];

/// Workspace-root files that change how every package builds.
const BUILD_CONFIG: [&str; 5] = [
    "Cargo.toml",
    ".cargo/config.toml",
    ".cargo/config",
    "rust-toolchain.toml",
    "rust-toolchain",
];

/// Under the workspace's target directory (`cargo metadata`'s `target_directory`).
const CERT_DIR: &str = "gentzen/certs";

/// Bumped whenever a field's meaning changes; old certs then read as stale, not broken.
const SCHEMA_VERSION: u32 = 1;

/// Where the cert for report name `package/module::fn[: property]` lives:
/// `<target>/gentzen/certs/<package>/<module>/<fn>[.<property>].json`.
fn cert_path(target_dir: &Path, report_name: &str) -> PathBuf {
    let (theorem, property) = report_name
        .split_once(": ")
        .map_or((report_name, None), |(t, p)| (t, Some(p)));
    // Only ASCII alphanumerics, `_` and `-` survive: anything else is unsafe on some filesystem.
    let clean = |s: &str| -> String {
        s.chars()
            .map(|c| {
                if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                    c
                } else {
                    '_'
                }
            })
            .collect()
    };
    let mut path = target_dir.join(CERT_DIR);
    let (package, module_path) = theorem.split_once('/').unwrap_or(("", theorem));
    path.push(clean(package));
    let mut segments: Vec<&str> = module_path.split("::").collect();
    let fn_name = segments.pop().unwrap_or_default();
    for segment in segments {
        path.push(clean(segment));
    }
    let file = match property {
        Some(property) => format!("{}.{}.json", clean(fn_name), clean(property)),
        None => format!("{}.json", clean(fn_name)),
    };
    path.join(file)
}

/// A cert as stored: its body, and the hash of the body's canonical encoding.
#[derive(Debug, Serialize, Deserialize)]
pub(crate) struct Cert {
    #[serde(flatten)]
    pub(crate) body: CertBody,
    /// Hash of the compact serialization of `body`; never part of its own input.
    pub(crate) cert_hash: Digest,
}

impl Cert {
    /// The cert for one report row, or `None` if its status claims nothing a cert can hold
    /// (failures, `sorry`). `dep_effective` is the `effective` of each `Dep::Cert` in `deps`;
    /// the caller has them because deps are certified first.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn build(
        theorem: String,
        tactic: String,
        status: &str,
        detail: String,
        inputs: &Inputs,
        deps: Vec<Dep>,
        dep_effective: impl IntoIterator<Item = Strength>,
        trusted: Vec<String>,
    ) -> Option<Self> {
        let status = Strength::from_status(status)?;
        // Weakest link: a proof resting on a sampled contract is only sampled.
        let effective = dep_effective.into_iter().fold(status, Strength::min);
        let body = CertBody {
            schema: SCHEMA_VERSION,
            hash: HASH_ALGORITHM.to_owned(),
            theorem,
            tactic,
            status,
            effective,
            detail,
            inputs: inputs.clone(),
            deps,
            trusted,
            witness: None,
        };
        let cert_hash = body.digest();
        Some(Cert { body, cert_hash })
    }
}

/// Names the algorithm in `CertBody::hash`; must match `sha256_hex`.
const HASH_ALGORITHM: &str = "sha256";

impl CertBody {
    /// `cert_hash`: SHA-256 of the compact JSON of the body. Field order is declaration order and
    /// every map is a `BTreeMap`, so the bytes are the same on every run. The checker calls this
    /// too, on the body it read back.
    pub(crate) fn digest(&self) -> Digest {
        let bytes = serde_json::to_vec(self).expect("a cert body always serializes");
        sha256_hex(&bytes)
    }
}

/// Lowercase hex SHA-256 of `bytes`.
pub(crate) fn sha256_hex(bytes: &[u8]) -> Digest {
    hex(Sha256::digest(bytes))
}

fn hex(hash: impl AsRef<[u8]>) -> Digest {
    use std::fmt::Write;
    let mut hex = String::with_capacity(64);
    for byte in hash.as_ref() {
        let _ = write!(hex, "{byte:02x}");
    }
    Digest(hex)
}

impl Strength {
    /// A report status as a strength; `None` for statuses a cert never holds. Must match the
    /// statuses gentzen-core's `report.rs` and `kani.rs` record (`exhaust` records `proved`).
    pub(crate) fn from_status(status: &str) -> Option<Self> {
        match status {
            "proved" => Some(Strength::Proved),
            "checked" => Some(Strength::Checked),
            "bounded" => Some(Strength::Bounded),
            "sampled" => Some(Strength::Sampled),
            _ => None,
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Strength::Sampled => "sampled",
            Strength::Bounded => "bounded",
            Strength::Checked => "checked",
            Strength::Proved => "proved",
        }
    }
}

/// Everything `cert_hash` covers.
#[derive(Debug, Serialize, Deserialize)]
pub(crate) struct CertBody {
    pub(crate) schema: u32,
    /// "sha256" — names the algorithm every `Digest` below uses.
    pub(crate) hash: String,
    /// Report name: `package/module::fn` or `package/module::fn: property`.
    pub(crate) theorem: String,
    pub(crate) tactic: String,
    /// The row's own verdict.
    pub(crate) status: Strength,
    /// Weakest of `status` and every dep's `effective`.
    pub(crate) effective: Strength,
    pub(crate) detail: String,
    pub(crate) inputs: Inputs,
    pub(crate) deps: Vec<Dep>,
    /// What the verdict trusts and no checker checks: "Kani", "CBMC", "Arbitrary of State"...
    pub(crate) trusted: Vec<String>,
    /// `None` until a tactic records one.
    pub(crate) witness: Option<Witness>,
}

/// Only what a cert can claim; failures and `sorry` never get one.
/// Declared weakest first, so the derived `Ord` makes `min` the weakest link.
#[derive(Debug, Serialize, Deserialize, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Strength {
    /// Random runs found no counterexample: evidence, not proof.
    Sampled,
    /// Every state within a depth bound holds.
    Bounded,
    /// Every state of a finite model holds.
    Checked,
    Proved,
}

/// Each named separately so staleness can say which one changed.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub(crate) struct Inputs {
    /// Workspace crates in the package's dep closure, by name: their sources and Cargo.toml.
    pub(crate) sources: BTreeMap<String, Digest>,
    pub(crate) lockfile: Digest,
    /// Root Cargo.toml, .cargo/config.toml, rust-toolchain.toml, whichever exist.
    pub(crate) build_config: Digest,
    /// `rustc -vV`, verbatim: readable beats hashed here.
    pub(crate) rustc: String,
    /// `None` for tactics that never ran Kani.
    pub(crate) kani: Option<String>,
    /// cargo-gentzen's version.
    pub(crate) gentzen: String,
    /// Meaning-changing flags only, e.g. ["-Z function-contracts", "-Z stubbing"].
    pub(crate) flags: Vec<String>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub(crate) enum Dep {
    /// A `uses` contract proved by another row.
    Cert {
        contract: String,
        theorem: String,
        cert_hash: Digest,
    },
    /// A `uses` contract nothing proves: assumed, and shown as such.
    Open { contract: String },
}

/// Lowercase hex; a newtype so a digest is never mixed up with any other string.
#[derive(Debug, Serialize, Deserialize, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[serde(transparent)]
pub(crate) struct Digest(pub(crate) String);

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
pub(crate) enum Witness {
    /// Replays the same runs: same seed and requested count give the same inputs.
    Sampled {
        seed: u64,
        /// What the tactic asked bolero for; replay needs this, not `accepted`.
        requested: usize,
        /// Runs that passed `assume` and held.
        accepted: usize,
    },
    /// (label, Debug of state) per step.
    Trace {
        steps: Vec<(String, String)>,
    },
    Invariant {
        file: String,
        digest: Digest,
    },
    Lrat {
        cnf: Digest,
        file: String,
        digest: Digest,
        cover: Option<String>,
    },
}

// ---------------------------------------------------------------------------------------------
// Binding: what a cert's `Inputs` are, computed from the workspace on disk.

/// What `cargo metadata` says about the workspace, reduced to what binding needs.
struct Workspace {
    root: PathBuf,
    target: PathBuf,
    /// Package id → (name, manifest dir) of every path package: workspace members and path
    /// deps. The lockfile covers registry and git packages.
    local: BTreeMap<String, (String, PathBuf)>,
    /// Workspace member name → package id.
    members: BTreeMap<String, String>,
    /// Package id → the ids it depends on, as cargo resolved them.
    deps: BTreeMap<String, Vec<String>>,
}

/// The workspace's target directory, where gentzen keeps certs and fuzzing corpora.
pub(crate) fn target_dir() -> Result<PathBuf, String> {
    Workspace::load().map(|ws| ws.target)
}

fn items(value: &serde_json::Value) -> impl Iterator<Item = &serde_json::Value> {
    value.as_array().into_iter().flatten()
}

fn text(value: &serde_json::Value, key: &str) -> Option<String> {
    value
        .get(key)
        .and_then(serde_json::Value::as_str)
        .map(str::to_owned)
}

impl Workspace {
    fn load() -> Result<Self, String> {
        let out = Command::new("cargo")
            .args(["metadata", "--format-version", "1"])
            .output()
            .map_err(|err| format!("cannot run cargo metadata: {err}"))?;
        if !out.status.success() {
            let stderr = String::from_utf8_lossy(&out.stderr);
            return Err(format!("cargo metadata failed:\n{stderr}"));
        }
        let meta: serde_json::Value = serde_json::from_slice(&out.stdout)
            .map_err(|err| format!("cannot read cargo metadata: {err}"))?;
        let (Some(root), Some(target)) = (
            text(&meta, "workspace_root"),
            text(&meta, "target_directory"),
        ) else {
            return Err("cargo metadata names no workspace root or target directory".to_owned());
        };
        let (mut local, mut names) = (BTreeMap::new(), BTreeMap::new());
        for package in items(&meta["packages"]) {
            let (Some(id), Some(name), Some(manifest)) = (
                text(package, "id"),
                text(package, "name"),
                text(package, "manifest_path"),
            ) else {
                continue;
            };
            names.insert(id.clone(), name.clone());
            // `source` is null exactly for path packages.
            if package
                .get("source")
                .is_none_or(serde_json::Value::is_null)
            {
                let dir = Path::new(&manifest).parent().unwrap_or(Path::new(""));
                local.insert(id, (name, dir.to_path_buf()));
            }
        }
        let members = items(&meta["workspace_members"])
            .filter_map(serde_json::Value::as_str)
            .filter_map(|id| Some((names.get(id)?.clone(), id.to_owned())))
            .collect();
        let mut deps = BTreeMap::new();
        for node in items(&meta["resolve"]["nodes"]) {
            let Some(id) = text(node, "id") else {
                continue;
            };
            let on = items(&node["deps"]).filter_map(|dep| text(dep, "pkg"));
            deps.insert(id, on.collect());
        }
        Ok(Workspace {
            root: root.into(),
            target: target.into(),
            local,
            members,
            deps,
        })
    }

    /// The path packages `package` builds with, itself included, as name → manifest dir.
    /// Includes dev-dependencies: theorems are tests.
    fn closure(&self, package: &str) -> Option<BTreeMap<String, PathBuf>> {
        let start = self.members.get(package)?;
        let (mut seen, mut queue) = (BTreeSet::new(), VecDeque::from([start.clone()]));
        let mut found = BTreeMap::new();
        while let Some(id) = queue.pop_front() {
            if !seen.insert(id.clone()) {
                continue;
            }
            if let Some((name, dir)) = self.local.get(&id) {
                found.insert(name.clone(), dir.clone());
            }
            queue.extend(self.deps.get(&id).into_iter().flatten().cloned());
        }
        Some(found)
    }
}

/// What every cert of one run shares.
struct Shared {
    lockfile: Digest,
    build_config: Digest,
    rustc: String,
    gentzen: String,
}

impl Shared {
    fn of(ws: &Workspace) -> Result<Self, String> {
        let lockfile = match fs::read(ws.root.join("Cargo.lock")) {
            Ok(bytes) => sha256_hex(&bytes),
            Err(err) if err.kind() == io::ErrorKind::NotFound => sha256_hex(b""),
            Err(err) => return Err(format!("cannot read Cargo.lock: {err}")),
        };
        // shortcut: only the workspace root's config; cargo also reads `.cargo/config.toml` in
        // every parent directory and `$CARGO_HOME`.
        let build_config = hash_files(&ws.root, &BUILD_CONFIG)
            .map_err(|err| format!("cannot hash the build config: {err}"))?;
        // The rustc cargo would use, from the workspace root so `rust-toolchain` applies.
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let out = Command::new(&rustc)
            .arg("-vV")
            .current_dir(&ws.root)
            .output()
            .map_err(|err| format!("cannot run rustc -vV: {err}"))?;
        if !out.status.success() {
            return Err("rustc -vV failed".to_owned());
        }
        Ok(Shared {
            lockfile,
            build_config,
            rustc: String::from_utf8_lossy(&out.stdout).trim_end().to_owned(),
            gentzen: env!("CARGO_PKG_VERSION").to_owned(),
        })
    }
}

/// Computes `Inputs`, hashing each package's sources once per run.
struct Binder {
    ws: Workspace,
    shared: Shared,
    /// `cargo kani --version`, asked once and only if a Kani verdict needs it.
    kani: Option<Option<String>>,
    /// Package → its `Inputs::sources`.
    sources: BTreeMap<String, BTreeMap<String, Digest>>,
}

impl Binder {
    fn new() -> Result<Self, String> {
        let ws = Workspace::load()?;
        let shared = Shared::of(&ws)?;
        Ok(Binder {
            ws,
            shared,
            kani: None,
            sources: BTreeMap::new(),
        })
    }

    /// What a row of `package` is bound to; `kani` for a verdict Kani reached.
    fn inputs(&mut self, package: &str, kani: bool) -> Result<Inputs, String> {
        if !self.sources.contains_key(package) {
            let closure = self
                .ws
                .closure(package)
                .ok_or_else(|| format!("{package} is not a member of this workspace"))?;
            let mut sources = BTreeMap::new();
            for (name, dir) in closure {
                let digest = hash_tree(&dir)
                    .map_err(|err| format!("cannot hash {}: {err}", dir.display()))?;
                sources.insert(name, digest);
            }
            self.sources.insert(package.to_owned(), sources);
        }
        let kani = if kani {
            let version = self.kani.get_or_insert_with(crate::kani::kani_version);
            Some(
                version
                    .clone()
                    .ok_or("Kani reached this verdict, but `cargo kani --version` fails")?,
            )
        } else {
            None
        };
        Ok(Inputs {
            sources: self.sources[package].clone(),
            lockfile: self.shared.lockfile.clone(),
            build_config: self.shared.build_config.clone(),
            rustc: self.shared.rustc.clone(),
            flags: match kani {
                Some(_) => KANI_FLAGS.iter().map(|flag| (*flag).to_owned()).collect(),
                None => Vec::new(),
            },
            kani,
            gentzen: self.shared.gentzen.clone(),
        })
    }
}

/// One digest of every file under `dir` by relative path, so editing, adding, moving or removing
/// any file changes it. Skips `target` and dot-entries (`.git`, editor state).
// shortcut: symlinks are skipped, not followed; a symlinked source file goes unhashed.
fn hash_tree(dir: &Path) -> io::Result<Digest> {
    let mut files = Vec::new();
    list_files(dir, "", &mut files)?;
    files.sort();
    let mut hasher = Sha256::new();
    for relative in files {
        let bytes = fs::read(dir.join(&relative))?;
        feed(&mut hasher, relative.as_bytes());
        feed(&mut hasher, &bytes);
    }
    Ok(hex(hasher.finalize()))
}

/// Relative paths, `/`-separated, of the files under `dir`.
fn list_files(dir: &Path, prefix: &str, files: &mut Vec<String>) -> io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let name = entry.file_name().to_string_lossy().into_owned();
        if name.starts_with('.') || name == "target" {
            continue;
        }
        let relative = if prefix.is_empty() {
            name
        } else {
            format!("{prefix}/{name}")
        };
        let kind = entry.file_type()?;
        if kind.is_dir() {
            list_files(&entry.path(), &relative, files)?;
        } else if kind.is_file() {
            files.push(relative);
        }
    }
    Ok(())
}

/// One digest of whichever of `names` exist under `root`.
fn hash_files(root: &Path, names: &[&str]) -> io::Result<Digest> {
    let mut hasher = Sha256::new();
    for name in names {
        match fs::read(root.join(name)) {
            Ok(bytes) => {
                feed(&mut hasher, name.as_bytes());
                feed(&mut hasher, &bytes);
            }
            Err(err) if err.kind() == io::ErrorKind::NotFound => {}
            Err(err) => return Err(err),
        }
    }
    Ok(hex(hasher.finalize()))
}

/// Length-prefixed, so no two different sequences of fields feed the same bytes.
fn feed(hasher: &mut Sha256, bytes: &[u8]) {
    hasher.update((bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

// ---------------------------------------------------------------------------------------------
// Building: report rows to certs, contracts first.

/// A verdict Kani reached: a Kani tactic's `proved`, or a hand-written proof (`kani`).
fn kani_proved(tactic: &str, status: &str) -> bool {
    status == "proved" && (tactic == "kani" || crate::KANI_TACTICS.contains(&tactic))
}

fn package_of(name: &str) -> &str {
    name.split_once('/').map_or("", |(package, _)| package)
}

fn fn_of(name: &str) -> &str {
    name.rsplit_once("::").map_or(name, |(_, function)| function)
}

/// The trust list of a row's detail: `..; trusts Kani, CBMC and X` → `[Kani, CBMC, X]`.
// shortcut: parsed back out of the detail; record it as its own field in `verdicts.tsv` once
// the format changes anyway.
fn trusted_of(detail: &str) -> Vec<String> {
    let Some((_, list)) = detail.split_once("trusts ") else {
        return Vec::new();
    };
    // `merge_kani` appends the contracts a proof used; those are deps, not trust.
    let list = list
        .split(", and the contracts of ")
        .next()
        .unwrap_or(list);
    let mut parts: Vec<&str> = list.split(", ").collect();
    // Only the last `and` joins two items: `X and Y`, `X, Y and the `Arbitrary` of a and b`.
    if let Some(last) = parts.pop() {
        match last.split_once(" and ") {
            Some((left, right)) => parts.extend([left, right]),
            None => parts.push(last),
        }
    }
    parts
        .into_iter()
        .map(str::trim)
        .filter(|part| !part.is_empty())
        .map(str::to_owned)
        .collect()
}

/// Each `uses` contract of row `name`, with the row proving it: a `contract` row for that fn,
/// in the same package if there is one, else anywhere. `None` if no row, or more than one.
fn resolve_uses<'a>(
    report: &'a BTreeMap<String, Entry>,
    name: &str,
) -> Vec<(String, Option<&'a str>)> {
    let package = package_of(name);
    let uses = report[name].uses.split(", ").filter(|c| !c.is_empty());
    uses.map(|contract| {
        let proving = |same_package: bool| -> Vec<&'a str> {
            let rows = report.iter().filter(|(row, entry)| {
                entry.tactic == "contract"
                    && fn_of(row) == contract
                    && (package_of(row) == package) == same_package
            });
            rows.map(|(row, _)| row.as_str()).collect()
        };
        let mut found = proving(true);
        if found.is_empty() {
            found = proving(false);
        }
        let theorem = match found.as_slice() {
            [one] => Some(*one),
            _ => None,
        };
        (contract.to_owned(), theorem)
    })
    .collect()
}

type Edges<'a> = BTreeMap<&'a str, Vec<(String, Option<&'a str>)>>;

/// Whether `start` reaches itself through the rows proving its contracts.
fn on_cycle<'a>(start: &str, edges: &Edges<'a>) -> bool {
    let deps = |node: &str| -> Vec<&'a str> {
        edges
            .get(node)
            .map(|uses| uses.iter().filter_map(|(_, theorem)| *theorem).collect())
            .unwrap_or_default()
    };
    let (mut stack, mut seen) = (deps(start), BTreeSet::new());
    while let Some(node) = stack.pop() {
        if node == start {
            return true;
        }
        if seen.insert(node) {
            stack.extend(deps(node));
        }
    }
    false
}

struct Certifier<'a, 'f> {
    report: &'a BTreeMap<String, Entry>,
    edges: Edges<'a>,
    inputs: &'f mut dyn FnMut(&str, bool) -> Result<Inputs, String>,
    done: BTreeMap<&'a str, Option<Cert>>,
    problems: Vec<String>,
}

impl<'a> Certifier<'a, '_> {
    /// The `(cert_hash, effective)` of row `name`'s cert, building it (and its deps') once.
    fn cert(&mut self, name: &'a str) -> Option<(Digest, Strength)> {
        if !self.done.contains_key(name) {
            let cert = self.build(name);
            self.done.insert(name, cert);
        }
        let cert = self.done[name].as_ref()?;
        Some((cert.cert_hash.clone(), cert.body.effective))
    }

    fn build(&mut self, name: &'a str) -> Option<Cert> {
        // Through the `'a` reference, so `entry` outlives the `&mut self` calls below.
        let report = self.report;
        let entry = &report[name];
        // Recorded twice: which run the cert would describe is unknown.
        if entry.ambiguous || Strength::from_status(&entry.status).is_none() {
            return None;
        }
        if on_cycle(name, &self.edges) {
            self.problems.push(format!(
                "{name}: its contracts depend on each other, so nothing proves them"
            ));
            return None;
        }
        let uses = self.edges.get(name).cloned().unwrap_or_default();
        let (mut deps, mut dep_effective) = (Vec::new(), Vec::new());
        for (contract, theorem) in uses {
            match theorem.and_then(|theorem| Some((theorem, self.cert(theorem)?))) {
                Some((theorem, (cert_hash, effective))) => {
                    deps.push(Dep::Cert {
                        contract,
                        theorem: theorem.to_owned(),
                        cert_hash,
                    });
                    dep_effective.push(effective);
                }
                // No row proves it, or that row earned no cert.
                None => deps.push(Dep::Open { contract }),
            }
        }
        let kani = kani_proved(&entry.tactic, &entry.status);
        let inputs = match (self.inputs)(package_of(name), kani) {
            Ok(inputs) => inputs,
            Err(err) => {
                self.problems.push(format!("{name}: {err}"));
                return None;
            }
        };
        Cert::build(
            name.to_owned(),
            entry.tactic.clone(),
            &entry.status,
            entry.detail.clone(),
            &inputs,
            deps,
            dep_effective,
            trusted_of(&entry.detail),
        )
    }
}

/// Every report row's cert, `None` for rows that earn none, and why some could not be built.
fn certify(
    report: &BTreeMap<String, Entry>,
    inputs: &mut dyn FnMut(&str, bool) -> Result<Inputs, String>,
) -> (BTreeMap<String, Option<Cert>>, Vec<String>) {
    let edges = report
        .keys()
        .map(|name| (name.as_str(), resolve_uses(report, name)))
        .collect();
    let mut certifier = Certifier {
        report,
        edges,
        inputs,
        done: BTreeMap::new(),
        problems: Vec::new(),
    };
    for name in report.keys() {
        certifier.cert(name);
    }
    let certs = certifier.done.into_iter();
    let certs = certs.map(|(name, cert)| (name.to_owned(), cert)).collect();
    (certs, certifier.problems)
}

/// Writes a cert for every row that earns one and deletes the cert of every row that no longer
/// does. Rows this run did not select keep theirs.
pub(crate) fn write_certs(report: &BTreeMap<String, Entry>, verbose: bool) {
    if report.is_empty() {
        return;
    }
    let mut binder = match Binder::new() {
        Ok(binder) => binder,
        Err(err) => {
            progress::say(&format!("  {} certs not written: {err}", yellow("~")));
            return;
        }
    };
    let (certs, mut problems) = certify(report, &mut |package: &str, kani: bool| {
        binder.inputs(package, kani)
    });
    let mut written = 0;
    for (name, cert) in &certs {
        let path = cert_path(&binder.ws.target, name);
        let done = match cert {
            Some(cert) => write_cert(&path, cert).map(|()| written += 1),
            None => remove(&path),
        };
        if let Err(err) = done {
            problems.push(format!("{}: {err}", path.display()));
        }
    }
    let dir = binder.ws.target.join(CERT_DIR);
    let shown = dir.strip_prefix(&binder.ws.root).unwrap_or(&dir);
    if verbose {
        progress::say(&format!(
            "  {} {written} certs {}",
            green("✓"),
            dim(&format!("in {}", shown.display()))
        ));
    }
    for problem in problems {
        progress::say(&format!("  {} no cert: {problem}", yellow("~")));
    }
}

fn write_cert(path: &Path, cert: &Cert) -> io::Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    let json = serde_json::to_string_pretty(cert).map_err(io::Error::other)?;
    fs::write(path, json + "\n")
}

fn remove(path: &Path) -> io::Result<()> {
    match fs::remove_file(path) {
        Err(err) if err.kind() != io::ErrorKind::NotFound => Err(err),
        _ => Ok(()),
    }
}

// ---------------------------------------------------------------------------------------------
// Checking: `cargo gentzen certs`. Reads and recomputes; never proves anything.

#[derive(Debug, Clone, PartialEq, Eq)]
enum Health {
    /// Untouched, bound to the code as it is now, its contracts valid too.
    Valid,
    /// Untouched, but something it is bound to changed: these.
    Stale(Vec<String>),
    /// Tampered with, unreadable, or resting on a broken contract cert.
    Broken(String),
}

/// What changed between the inputs a cert was bound to and the inputs now.
fn changed_inputs(then: &Inputs, now: &Inputs) -> Vec<String> {
    let mut changed = Vec::new();
    for (name, digest) in &then.sources {
        match now.sources.get(name) {
            Some(now) if now == digest => {}
            Some(_) => changed.push(format!("sources of {name} changed")),
            None => changed.push(format!("no longer builds with {name}")),
        }
    }
    let added = now.sources.keys().filter(|name| !then.sources.contains_key(*name));
    changed.extend(added.map(|name| format!("now builds with {name}")));
    let fields = [
        (then.lockfile != now.lockfile, "Cargo.lock changed"),
        (
            then.build_config != now.build_config,
            "build config changed (Cargo.toml, .cargo/config.toml or rust-toolchain)",
        ),
        (then.rustc != now.rustc, "rustc changed"),
        (then.kani != now.kani, "Kani changed"),
        (then.gentzen != now.gentzen, "cargo-gentzen changed"),
        (then.flags != now.flags, "Kani flags changed"),
    ];
    let differ = fields.into_iter().filter(|(differs, _)| *differs);
    changed.extend(differ.map(|(_, why)| why.to_owned()));
    changed
}

/// A cert file as a `Cert`; a cert of another schema is stale, not broken.
fn read_cert(path: &Path) -> Result<Cert, Health> {
    let text = fs::read_to_string(path)
        .map_err(|err| Health::Broken(format!("unreadable: {err}")))?;
    let value: serde_json::Value = serde_json::from_str(&text)
        .map_err(|err| Health::Broken(format!("not JSON: {err}")))?;
    let schema = value.get("schema").and_then(serde_json::Value::as_u64);
    if schema != Some(u64::from(SCHEMA_VERSION)) {
        let schema = schema.map_or_else(|| "?".to_owned(), |schema| schema.to_string());
        return Err(Health::Stale(vec![format!(
            "written by cert schema {schema}, this is {SCHEMA_VERSION}"
        )]));
    }
    serde_json::from_value(value).map_err(|err| Health::Broken(format!("not a cert: {err}")))
}

struct Checker<'a> {
    certs: &'a BTreeMap<String, Cert>,
    binder: &'a mut Binder,
    health: BTreeMap<&'a str, Health>,
    /// Certs being assessed, to catch contracts that depend on each other.
    visiting: BTreeSet<&'a str>,
}

impl<'a> Checker<'a> {
    fn health(&mut self, name: &'a str) -> Health {
        if let Some(health) = self.health.get(name) {
            return health.clone();
        }
        if !self.visiting.insert(name) {
            return Health::Broken("its contracts depend on each other".to_owned());
        }
        let health = self.assess(name);
        self.visiting.remove(name);
        self.health.insert(name, health.clone());
        health
    }

    fn assess(&mut self, name: &'a str) -> Health {
        let certs = self.certs;
        let cert = &certs[name];
        let body = &cert.body;
        // 1. Integrity.
        if body.digest() != cert.cert_hash {
            return Health::Broken("edited or corrupted: cert_hash does not match".to_owned());
        }
        if body.hash != HASH_ALGORITHM {
            let why = format!("hashed with {}, this is {HASH_ALGORITHM}", body.hash);
            return Health::Stale(vec![why]);
        }
        // 2. Freshness.
        let package = package_of(name);
        let mut changed = match self.binder.inputs(package, body.inputs.kani.is_some()) {
            Ok(now) => changed_inputs(&body.inputs, &now),
            Err(err) => vec![err],
        };
        // 3. Dependencies.
        let (mut effective, mut deps_current) = (body.status, true);
        for dep in &body.deps {
            let Dep::Cert {
                theorem, cert_hash, ..
            } = dep
            else {
                continue;
            };
            let Some((key, dep_cert)) = certs.get_key_value(theorem.as_str()) else {
                return Health::Broken(format!("the cert of its contract {theorem} is missing"));
            };
            if dep_cert.cert_hash != *cert_hash {
                deps_current = false;
                changed.push(format!("{theorem} was certified again since"));
                continue;
            }
            match self.health(key) {
                Health::Valid => {}
                Health::Stale(_) => changed.push(format!("{theorem} is stale")),
                Health::Broken(_) => {
                    return Health::Broken(format!("the cert of its contract {theorem} is broken"));
                }
            }
            effective = effective.min(dep_cert.body.effective);
        }
        if deps_current && effective != body.effective {
            return Health::Broken(format!(
                "says {}, but the weakest of it and its contracts is {}",
                body.effective.name(),
                effective.name()
            ));
        }
        if changed.is_empty() {
            Health::Valid
        } else {
            Health::Stale(changed)
        }
    }
}

fn print_health(name: &str, health: &Health, cert: Option<&Cert>) {
    match health {
        Health::Valid => {
            let mut notes = Vec::new();
            if let Some(cert) = cert {
                notes.push(cert.body.effective.name().to_owned());
                let open: Vec<&str> = cert
                    .body
                    .deps
                    .iter()
                    .filter_map(|dep| match dep {
                        Dep::Open { contract } => Some(contract.as_str()),
                        Dep::Cert { .. } => None,
                    })
                    .collect();
                if !open.is_empty() {
                    notes.push(format!("assumes the contracts of {}", open.join(", ")));
                }
            }
            let notes = dim(&format!("({})", notes.join("; ")));
            println!("  {} {name}  {notes}", green("✓ valid "));
        }
        Health::Stale(why) => {
            let why = dim(&format!("({})", why.join(", ")));
            println!("  {} {name}  {why}", yellow("~ stale "));
        }
        Health::Broken(why) => println!("  {} {name}  {}", red("✗ broken"), dim(&format!("({why})"))),
    }
}

/// `cargo gentzen certs`: every cert's health, the trust base of the valid ones, and success only
/// if every cert is valid.
pub(crate) fn check_certs() -> ExitCode {
    let mut binder = match Binder::new() {
        Ok(binder) => binder,
        Err(err) => {
            eprintln!("cannot check certs: {err}");
            return ExitCode::FAILURE;
        }
    };
    let root = binder.ws.target.join(CERT_DIR);
    let mut files = Vec::new();
    match list_files(&root, "", &mut files) {
        Err(err) if err.kind() != io::ErrorKind::NotFound => {
            eprintln!("cannot list {}: {err}", root.display());
            return ExitCode::FAILURE;
        }
        _ => {}
    }
    files.retain(|file| file.ends_with(".json"));
    files.sort();
    let mut certs = BTreeMap::new();
    // Files that never became a cert: unreadable, another schema, or under the wrong name.
    let mut rejected = Vec::new();
    for relative in files {
        let path = root.join(&relative);
        match read_cert(&path) {
            Ok(cert) if cert_path(&binder.ws.target, &cert.body.theorem) == path => {
                certs.insert(cert.body.theorem.clone(), cert);
            }
            Ok(_) => rejected.push((
                relative,
                Health::Broken("stored under another theorem's name".to_owned()),
            )),
            Err(health) => rejected.push((relative, health)),
        }
    }
    if certs.is_empty() && rejected.is_empty() {
        println!(
            "  {} no certs in {}: run `cargo gentzen` first",
            red("✗"),
            root.display()
        );
        return ExitCode::FAILURE;
    }
    println!("\n{}", bold("gentzen certs"));
    let certs = &certs;
    let mut checker = Checker {
        certs,
        binder: &mut binder,
        health: BTreeMap::new(),
        visiting: BTreeSet::new(),
    };
    let (mut valid, mut stale, mut broken, mut unwitnessed) = (0, 0, 0, 0);
    let mut trusted = BTreeSet::new();
    for (name, cert) in certs {
        let health = checker.health(name);
        print_health(name, &health, Some(cert));
        match health {
            Health::Valid => {
                valid += 1;
                trusted.extend(cert.body.trusted.iter().cloned());
                unwitnessed += usize::from(cert.body.witness.is_none());
            }
            Health::Stale(_) => stale += 1,
            Health::Broken(_) => broken += 1,
        }
    }
    for (file, health) in &rejected {
        print_health(file, health, None);
        match health {
            Health::Stale(_) => stale += 1,
            _ => broken += 1,
        }
    }
    if !trusted.is_empty() {
        let trusted = Vec::from_iter(trusted).join(", ");
        println!("  trusted, not checked: {}", dim(&trusted));
    }
    if unwitnessed > 0 {
        println!(
            "  {}",
            dim(&format!(
                "{unwitnessed} valid certs carry no witness: their verdicts are trusted, not re-checked"
            ))
        );
    }
    let summary = [
        green(&format!("{valid} valid")),
        yellow(&format!("{stale} stale")),
        red(&format!("{broken} broken")),
    ];
    println!("  {}", summary.join(&dim(" · ")));
    if stale + broken == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn entry(status: &str, tactic: &str, uses: &str) -> Entry {
        Entry {
            status: status.to_owned(),
            tactic: tactic.to_owned(),
            detail: "all inputs (Kani); trusts Kani and CBMC".to_owned(),
            ambiguous: false,
            uses: uses.to_owned(),
            took: None,
        }
    }

    fn inputs() -> Inputs {
        Inputs {
            sources: BTreeMap::from([("p".to_owned(), Digest("00".to_owned()))]),
            lockfile: Digest("11".to_owned()),
            build_config: Digest("22".to_owned()),
            rustc: "rustc".to_owned(),
            kani: None,
            gentzen: "0".to_owned(),
            flags: Vec::new(),
        }
    }

    fn certify_all(report: &BTreeMap<String, Entry>) -> (BTreeMap<String, Option<Cert>>, Vec<String>) {
        certify(report, &mut |_: &str, _: bool| Ok(inputs()))
    }

    #[test]
    fn cert_paths_keep_package_module_and_property() {
        let target = Path::new("/t");
        assert_eq!(
            cert_path(target, "pkg/a::b::f"),
            Path::new("/t/gentzen/certs/pkg/a/b/f.json")
        );
        assert_eq!(
            cert_path(target, "pkg/a::f: theorem 1"),
            Path::new("/t/gentzen/certs/pkg/a/f.theorem_1.json")
        );
    }

    #[test]
    fn trusted_splits_the_trust_list() {
        assert_eq!(
            trusted_of("all inputs (Kani); trusts Kani and CBMC"),
            ["Kani", "CBMC"]
        );
        assert_eq!(
            trusted_of("x; trusts Kani, CBMC and the `Arbitrary` of state and action"),
            ["Kani", "CBMC", "the `Arbitrary` of state and action"]
        );
        assert_eq!(
            trusted_of("p; trusts Kani and CBMC, and the contracts of f (see their own rows)"),
            ["Kani", "CBMC"]
        );
        assert!(trusted_of("1000 runs").is_empty());
    }

    #[test]
    fn a_weak_contract_weakens_the_proof() {
        let report = BTreeMap::from([
            ("p/m::share".to_owned(), entry("sampled", "contract", "")),
            ("p/t::split".to_owned(), entry("proved", "bv_decide", "share")),
        ]);
        let (certs, problems) = certify_all(&report);
        assert!(problems.is_empty(), "{problems:?}");
        let proof = certs["p/t::split"].as_ref().expect("certified");
        assert_eq!(proof.body.status, Strength::Proved);
        assert_eq!(proof.body.effective, Strength::Sampled);
        let contract = certs["p/m::share"].as_ref().expect("certified");
        assert!(matches!(
            &proof.body.deps[..],
            [Dep::Cert { theorem, cert_hash, .. }]
                if theorem == "p/m::share" && *cert_hash == contract.cert_hash
        ));
    }

    #[test]
    fn an_unproved_contract_is_open() {
        let report = BTreeMap::from([
            ("p/m::share".to_owned(), entry("refuted", "contract", "")),
            ("p/t::split".to_owned(), entry("proved", "bv_decide", "share")),
        ]);
        let (certs, _) = certify_all(&report);
        assert!(certs["p/m::share"].is_none());
        let proof = certs["p/t::split"].as_ref().expect("certified");
        assert!(matches!(&proof.body.deps[..], [Dep::Open { contract }] if contract == "share"));
        assert_eq!(proof.body.effective, Strength::Proved);
    }

    #[test]
    fn failures_sorry_and_ambiguous_rows_get_no_cert() {
        let mut twice = entry("proved", "bv_decide", "");
        twice.ambiguous = true;
        let report = BTreeMap::from([
            ("p/a".to_owned(), entry("refuted", "plausible", "")),
            ("p/b".to_owned(), entry("sorry", "", "")),
            ("p/c".to_owned(), twice),
            ("p/d".to_owned(), entry("checked", "decide", "")),
        ]);
        let (certs, _) = certify_all(&report);
        let certified: Vec<&str> = certs
            .iter()
            .filter(|(_, cert)| cert.is_some())
            .map(|(name, _)| name.as_str())
            .collect();
        assert_eq!(certified, ["p/d"]);
    }

    #[test]
    fn contracts_that_depend_on_each_other_get_no_cert() {
        let report = BTreeMap::from([
            ("p/m::a".to_owned(), entry("proved", "contract", "b")),
            ("p/m::b".to_owned(), entry("proved", "contract", "a")),
        ]);
        let (certs, problems) = certify_all(&report);
        assert!(certs.values().all(Option::is_none));
        assert_eq!(problems.len(), 2);
    }

    #[test]
    fn the_digest_covers_the_body() {
        let build = |detail: &str| {
            let cert = Cert::build(
                "p/t".to_owned(),
                "decide".to_owned(),
                "checked",
                detail.to_owned(),
                &inputs(),
                Vec::new(),
                Vec::<Strength>::new(),
                Vec::new(),
            );
            cert.expect("checked is certified").cert_hash
        };
        assert_eq!(build("a"), build("a"));
        assert_ne!(build("a"), build("b"));
    }

    #[test]
    fn the_tree_hash_sees_edits_but_not_target() {
        let dir = std::env::temp_dir().join(format!("gentzen-cert-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("src")).expect("temp dir");
        fs::create_dir_all(dir.join("target")).expect("temp dir");
        fs::write(dir.join("src/lib.rs"), "fn a() {}").expect("write");
        let before = hash_tree(&dir).expect("hash");
        fs::write(dir.join("target/out"), "build output").expect("write");
        assert_eq!(hash_tree(&dir).expect("hash"), before);
        fs::write(dir.join("src/lib.rs"), "fn b() {}").expect("write");
        assert_ne!(hash_tree(&dir).expect("hash"), before);
        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn changed_inputs_name_what_changed() {
        let then = inputs();
        let mut now = inputs();
        now.lockfile = Digest("99".to_owned());
        now.sources.insert("q".to_owned(), Digest("33".to_owned()));
        assert_eq!(
            changed_inputs(&then, &now),
            ["now builds with q", "Cargo.lock changed"]
        );
    }
}
