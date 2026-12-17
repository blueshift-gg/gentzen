# gentzen

**Lean-style formal verification for Rust and Solana: every verdict says whether it was proved, checked or only sampled.**

```text
gentzen report
    status       tactic     elapsed  theorem
  ✓ proved       bv_decide    38.0s  payments::transfer_conserves
  solana::svm::pinocchio_vault::only_the_owner_withdraws
    ✓ checked      decide        2.1s  bob never gains
    ✓ proved       decide        12ms  alice can withdraw
  ~ sampled      plausible     41ms  payments::fee_is_monotonic
  3 theorems, 4 properties: 1 checked · 2 proved · 1 sampled in 41.0s
```

- [Install](#install)
- [Theorems](#theorems)
- [Tactics](#tactics)
- [Verdicts](#verdicts)
- [Certificates](#certificates)
- [Solana programs](#solana-programs)
- [`cargo gentzen`](#cargo-gentzen)
- [Layout](#layout)
- [Lean and TLA+](#lean-and-tla)
- [Limits](#limits)

## Install

Not published yet; depend on a checkout by path.

```toml
[dev-dependencies]
gentzen = { path = "../gentzen/crates/gentzen" }
gentzen-solana = { path = "../gentzen/crates/solana" }   # Solana theorems only

[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(kani)"] }
```

```sh
cargo install --locked --path crates/cargo-gentzen
cargo install --locked kani-verifier && cargo kani setup   # for bv_decide, induction, contract
cargo install cargo-bolero -f                               # for fuzz
cargo gentzen doctor
```

## Theorems

### Over all inputs

Arguments are the ∀ variables; `assume(..)` skips inputs that break a precondition.

```rust
/// A transfer moves value between two balances without creating or destroying any.
#[gentzen::theorem(by = bv_decide)]
fn transfer_conserves(from: u64, to: u64, amt: u64) -> bool {
    transfer(from, to, amt).is_none_or(|(f, t)| f as u128 + t as u128 == from as u128 + to as u128)
}

#[gentzen::theorem(by = plausible)]
fn fee_never_exceeds_amount(amount: u64, bps: u16) -> bool {
    gentzen::assume(bps <= 10_000);
    fee(amount, bps) <= amount
}
```

Your own types work via `#[derive(Clone, Debug, gentzen::Arbitrary)]` (non-generic structs and enums).

### Laws of your impls

`HashMap`, `BTreeMap` and `sort` assume your `Eq`, `Ord` and `Hash` agree; nothing checks it.
`#[gentzen::laws(..)]` makes each law a theorem, in a test-only module `<Type>_laws`:

```rust
#[derive(Clone, Debug, gentzen::Arbitrary)]
#[gentzen::laws(eq, ord, hash, clone)]          // then any theorem setting: `by = bv_decide`, `runs = 5_000`
struct Fraction { num: u8, den: NonZeroU8 }   // hand-written Eq, Ord, Hash: 1/2 == 2/4
```

| Law | Holds when |
|---|---|
| `eq` | `==` is reflexive, symmetric and transitive; `!=` is its negation |
| `ord` | `cmp` is a total order; `partial_cmp`, `<`, `<=`, `>`, `>=` and `==` agree with it |
| `hash` | `a == b` implies equal hashes (with `DefaultHasher`) |
| `clone` | `a.clone() == a` |

Only worth it for hand-written impls; std's derives obey the laws. Random values are rarely `==`,
so `eq` and `hash` need many `runs` under `plausible` (even `u8` fields match ~1 in 3,000), or
`by = bv_decide` for a Kani proof. The functions are in `gentzen::laws` for hand-written theorems.

### State machines

Return a `Spec`: a start state, actions, and what must hold.

```rust
#[gentzen::theorem(by = decide)]
fn vault_invariants() -> Spec<Vault> {
    spec(Vault::default())
        .action("deposit", [1, 5], Vault::deposit)       // tried with each listed arg
        .action("withdraw", [1, 5], Vault::withdraw)     // `Err` = not enabled
        .theorem("no overdraft", |v| v.balance <= v.deposited)
        .reachable("can be filled", |_, _, v| v.balance == 20)
}
```

| Method | Meaning |
|---|---|
| `.action(name, args, f)` | Step tried with every listed arg; `Err` disables it |
| `.action_any(name, f)` | Step with any `Arbitrary` arg; `plausible` only |
| `.theorem(name, \|s\| ..)` | Holds in every reachable state |
| `.step_theorem(name, \|before, label, after\| ..)` | Holds for every step |
| `.reachable(name, \|before, label, after\| ..)` | Some step satisfies it (guards against vacuity) |
| `.eventually(name, \|s\| ..)` | Every behavior reaches it (TLA+ `<>p`); `decide` only |
| `.leads_to(name, p, q)` | `p` is always followed by `q` (TLA+ `p ~> q`); `decide` only |
| `.fair(action)` / `.strong_fair(action)` | Weak / strong fairness per argument |
| `.refines(name, model, \|s\| ..)` | Every step maps to a model step or no change |
| `.sorry(reason)` | Leaves the previous theorem unchecked, on purpose |
| `.trusting(what)` | Names what the actions rely on |

State must be `Clone + Eq + Hash + Debug`; equal states are explored once.

**Liveness.** `decide` searches the whole state graph for a deadlock or fair cycle; the
counterexample ends with `↺ back to step k`. Nothing is fair unless `.fair`/`.strong_fair` says so.

### Induction

`decide` covers only the listed arguments. `by = induction` proves invariants for every
reachable state and every action:

```rust
#[gentzen::theorem(by = induction)]
fn vault_by_induction() -> Inductive<Vault, VaultOp> {
    inductive(Vault::default(), apply)   // apply: fn(&mut Vault, VaultOp) -> Result<..>
        .theorem("no overdraft", |v| v.balance <= v.deposited)
        .theorem("deposits capped", |v| v.deposited <= 20)
}
```

Kani proves the base case and the step. A refuted step is a counterexample to induction: the
state may be unreachable, meaning the invariant is too weak; add the missing fact and rerun.

### Refinement

`.refines` links a real program checked by `decide` to a model proved by `induction`: state
invariants of the model then hold for every program state `decide` reaches.
See `theorems/src/lamports.rs`.

### Contracts

```rust
#[gentzen_macros::contract(ensures(|result| match result {
    Some((f, t)) => *f == from - amt && *t == to + amt,
    None => amt > from || to.checked_add(amt).is_none(),
}))]
pub fn transfer(from: u64, to: u64, amt: u64) -> Option<(u64, u64)> { .. }

#[gentzen::theorem(by = bv_decide, uses = transfer)]   // assume the contract, skip the body
fn round_trip_restores(alice: u64, bob: u64, amt: u64) -> bool { .. }
```

Kani proves the contract once (tactic `contract`); `uses = ..` lets other proofs build on it.
Needs `gentzen-macros` as a normal dependency; normal builds keep only the fn.

### Loops of any length

`bv_decide` unrolls loops up to `unwind`. A loop invariant instead lets Kani prove the loop once,
for any number of iterations: put `#[gentzen::invariant(..)]` on the loop, and `#[gentzen_macros::invariants]`
(or `#[gentzen_macros::contract]`, `#[gentzen::theorem]`) on its fn.

```rust
#[gentzen_macros::invariants]
pub fn total(amounts: &[u8]) -> u32 {
    let (mut i, mut sum) = (0, 0u32);
    #[gentzen::invariant(i <= amounts.len() && sum <= 255 * i as u32)]
    while i < amounts.len() { sum += u32::from(amounts[i]); i += 1; }
    sum
}
```

The invariant must hold before each check of the loop condition; Kani proves that it does, then
uses it in place of the loop. This is partial correctness: Kani does not check that the loop ends.
`for` works only over iterators Kani supports, and Kani drops the label of a `for` or `while let`
loop. Normal builds drop the invariant. Kani needs
`#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]` at the crate root.

### Threads

A theorem with no arguments and no return value runs threads; its asserts must hold however they
interleave. Enable the `concurrency` feature of `gentzen` under `[target.'cfg(not(kani))'.dev-dependencies]` (Kani cannot build it); the code under test must use its `sync`
and `thread` instead of std's (swap them under `cfg(test)`), so the tactic controls every switch.

```rust
use gentzen::concurrency::{interleave, sync::{Arc, Mutex}, thread};

#[gentzen::theorem(by = interleave)]
fn locked_counter_loses_nothing() {
    let count = Arc::new(Mutex::new(0));
    let threads: Vec<_> = (0..2)
        .map(|_| { let count = count.clone(); thread::spawn(move || *count.lock().unwrap() += 1) })
        .collect();
    threads.into_iter().for_each(|t| t.join().unwrap());
    assert_eq!(*count.lock().unwrap(), 2);
}
```

A refutation prints the failing schedule; `gentzen::concurrency::replay(body, schedule)` reruns
exactly that one. Both tactics run threads one step at a time, so weak memory orderings
(`Relaxed`, `Acquire`) are treated as sequentially consistent.

## Tactics

| Tactic | For | Does | Verdict | Options |
|---|---|---|---|---|
| `bv_decide` | inputs | Kani proves every bit pattern | proved | `unwind` |
| `induction` | `Inductive` | Kani proves base case + step | proved | `unwind` |
| `contract` | `#[contract]` | Kani proves `requires ⇒ ensures` | proved | — |
| `plausible` | inputs, specs | Random inputs (shrunk) or random walks | sampled | `runs`, `steps` |
| `fuzz` | inputs | Coverage-guided inputs (libFuzzer via cargo-bolero) for `--fuzz-time`; random under `cargo test` | sampled | `runs` (`cargo test` only) |
| `decide` | specs | BFS of every reachable state; fair-cycle search for liveness | checked | `depth`, `max_states` |
| `interleave` | threads | Every interleaving, depth first | checked | `executions` (bound; reaching it is inconclusive) |
| `schedule` | threads | Random schedules with few preemptions (PCT) | sampled | `runs`, `depth` |

Under plain `cargo test`, the Kani tactics and `fuzz` only sample; `cargo gentzen` proves or fuzzes
(each `fuzz` theorem for `--fuzz-time` seconds, keeping its corpus in `target/gentzen/fuzz`).
Options go in the attribute:
`#[gentzen::theorem(by = decide, depth = 4)]`. `unwind = n` bounds a Kani proof's loops when
their count depends on the input; a bound too low leaves it `inconclusive`, not `refuted`.
`description = ".."` overrides the doc comment.

## Verdicts

| Status | Covers |
|---|---|
| **proved** | Every input or state (or a witness path for `reachable`) |
| **checked** | Every state of the finite model you listed |
| **bounded** | Every state within `depth = n` |
| **sampled** | Random inputs or walks: evidence, not proof |
| **sorry** | Nothing, on purpose |
| **refuted** | Counterexample (shortest trace for specs) |
| **unreachable** | A `reachable` theorem with no witness |
| **inconclusive** | Ran out of time or states, or past Kani's `unwind` bound |
| **vacuous** / **error** | `assume` excluded every input / the theorem itself failed |

Every passing row names what it **trusts** (like Lean's `#print axioms`; shown with `-v`). `.trusting(..)` is
declared by hand and not enforced.

## Certificates

Every passing row gets a JSON cert in `target/gentzen/certs/<package>/<module>/<fn>[.<property>].json`.
It binds the verdict to what produced it:

| Bound to | |
|---|---|
| Sources | Every workspace crate in the package's dependency closure |
| Build | `Cargo.lock`, root `Cargo.toml`, `.cargo/config.toml`, `rust-toolchain*`, `rustc -vV` |
| Tools | Kani version and flags (Kani verdicts), cargo-gentzen version |
| Contracts | The cert of each `uses = ..` contract (or marked assumed if none proves it); *effective* strength is the weakest in the chain |
| Trust | What the verdict trusts, e.g. Kani, CBMC |

```sh
cargo gentzen          # writes certs for passing rows; drops certs of rows that stopped passing
cargo gentzen certs    # re-checks every cert against the code now, proving nothing
```

`certs` reports each one as **valid**, **stale** (and what changed) or **broken** (tampered,
unreadable, or resting on a broken contract), lists the trust base of the valid ones, and
fails unless all are valid. Certs hold no witnesses yet: a valid cert says the verdict still
describes this code, not that a checker re-established it.

## Solana programs

`gentzen-solana` runs instructions on a real SVM ([mollusk](https://github.com/anza-xyz/mollusk)),
so theorems test the compiled `.so`. Full example: `theorems/src/solana/svm/pinocchio_vault.rs`.

```rust
#[gentzen::theorem(by = decide)]
fn only_the_owner_withdraws() -> Spec<Accounts> {
    let [alice, bob, vault, program] = ["alice", "bob", "vault", "vault_program"].map(address);
    let svm = Svm::default().program(&program, "pinocchio_vault").rent();
    spec(Accounts(vec![(alice, wallet), (bob, wallet), (vault, vault_account), system_program()]))
        .trusting(svm.trusted())
        .action("alice withdraws", [1, 5], svm.instruction(move |amt| withdraw(alice, true, amt)))
        .step_theorem("only a signed alice takes from the vault", move |before, label, after| {
            after.get(&vault).lamports >= before.get(&vault).lamports
                || label.starts_with("alice withdraws(")
        })
}
```

| API | Does |
|---|---|
| `address("alice")` | Fixed address, printed as `alice` |
| `wallet(lamports)` | System-owned account |
| `Svm::default().program(&id, "name")` | Loads `name.so` from `tests/fixtures`, `$SBF_OUT_DIR` or cwd |
| `svm.instruction(\|arg\| ix)` | One-instruction action; failure = not enabled |
| `svm.transaction(payer, \|arg\| vec![..])` | Atomic multi-instruction action |
| `.rent()` | Rejects steps leaving an account rent-paying (SIMD-0392) |
| `svm.trusted()` | The SVM and every loaded `.so`, for `.trusting(..)` |

Track every account an instruction touches. No fees, no compute limit. Keep models small: give
wallets just above rent minimum, and use `plausible` + `action_any` for wide amounts.
Programs live in `theorems/solana-programs/`; rebuild fixtures with `scripts/build-programs.sh`,
which also builds Blueshift Vector from a `../vector` checkout at the rev `theorems/Cargo.toml` pins.

## `cargo gentzen`

```text
cargo gentzen [-v] [--by TACTICS] [--timeout SECS] [--fuzz-time SECS] [--json FILE] [FILTER]
cargo gentzen doctor
cargo gentzen certs
```

| | |
|---|---|
| *(none)* | Every theorem, then Kani proofs; writes certs |
| `--by decide,plausible` | Only these tactics (no solver) |
| `--by bv_decide,induction` | Only Kani proofs; missing Kani is an error |
| `--timeout SECS` | Kani limit per proof (default 300, `0` = none) |
| `--fuzz-time SECS` | How long each `fuzz` theorem fuzzes (default 10) |
| `--json FILE` | Also writes every row (theorem, status, tactic, detail, seconds, doc) to FILE |
| `-v`, `--verbose` | Each theorem's doc, time and evidence (runs, trust, witnesses), and the test and cert counts; failures always show theirs |
| `FILTER` | Name substring, e.g. `alpenglow` or `package/module::fn` |
| `doctor` | Checks Kani is installed and usable |
| `certs` | Checks every cert: valid, stale or broken |

A selection that matches nothing fails. Plain `#[test]`s are left to `cargo test`.

## Layout

| Path | Contents |
|---|---|
| `crates/gentzen` | The crate to depend on; re-exports the tactics |
| `crates/core` | `Spec`, theorems, verdicts, report |
| `crates/tactic` | Tactics: `decide`, `bv_decide`, `contract`, `plausible`, `induction`; `concurrency` (`interleave`, `schedule`, `sync`/`thread`) behind a feature |
| `crates/macros` | `#[theorem]`, `#[contract]`, `#[derive(Arbitrary)]`, `#[laws]` |
| `crates/solana` | Accounts, SVM, rent |
| `crates/cargo-gentzen` | The CLI and certificates |
| `theorems/` | Examples: payments, vault, Solana runtime, pinocchio vault, Blueshift Vector, Alpenglow, Falcon |
| `scripts/build-programs.sh` | Builds `theorems/solana-programs/*` and Vector's Ed25519 program into fixtures |

## Lean and TLA+

gentzen borrows Lean 4's vocabulary, not its kernel: tactics are trusted, and each row says which.

| gentzen | From | Difference |
|---|---|---|
| `theorem`, `by`, `sorry`, `assume` | Lean 4 | — |
| `plausible` | Lean's Plausible | Spec walks not shrunk |
| `bv_decide` | Lean's `bv_decide` | Trusts Kani; no LRAT check |
| `induction` | Lean's `induction`, TLAPS invariants | Kani checks the step |
| `decide` | TLC model checking | Reports `checked`, not `proved` |
| `Spec`, `.eventually`, `.fair`, … | TLA+ `Init`/`Next`, `<>`, `~>`, `WF`, `SF` | Finite model only |
| `.refines` | TLA+ refinement | Checked on reached states only |
| `#[contract]`, `uses` | Verus/Prusti, Kani contracts | No proof certificate |

## Limits

- **Certs bind, they don't re-check.** Kani's SAT result is trusted; LRAT checking
  (CaDiCaL + cake_lpr) is planned ([ROADMAP.md](ROADMAP.md)).
- **No Lean export.** Proofs for every network size need Lean or Verus ([ROADMAP.md](ROADMAP.md)).
- **No SVM under Kani.** Solana programs are only `checked`/`sampled`; proofs cover Rust models.
- **Liveness is finite-model only**, and `plausible` can't check it.
- **Induction is over reachable states only**, not structure or size.
- **`checked` is only as wide as its arguments.** Pair `decide` with `plausible` + `action_any`.
- **Trust base is hand-declared**, and committed `.so` files are tested as built.
- **Kani can be slow** on wide mul/div; `--timeout` makes it `inconclusive`.

## License

Dual-licensed under either of:

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE) or http://www.apache.org/licenses/LICENSE-2.0)
- MIT license ([LICENSE-MIT](LICENSE-MIT) or http://opensource.org/licenses/MIT)

at your option.
