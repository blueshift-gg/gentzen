# gentzen

**Lean-style formal verification for Rust and Solana, with an honest label when a theorem is only checked or sampled.**

```text
gentzen report
  payments::transfer_conserves — A transfer moves value between two balances without creating or destroying any.
    ✓ proved       bv_decide  all inputs (Kani); trusts Kani and CBMC
  solana::svm::pinocchio_vault::only_the_owner_withdraws — Only alice's signed withdrawal takes from her vault, and no order of calls mints or burns.
    ✓ checked      decide     bob never gains  (all 176 states of a finite model (the listed arguments); trusts the decide search, the mollusk SVM, pinocchio_vault.so)
    ✓ proved       decide     alice can withdraw  (reached in 2 steps: alice deposits(1) → alice withdraws(1); trusts …)
  payments::fee_is_monotonic — A larger amount never pays a smaller fee.
    ~ sampled      plausible  391 runs; trusts bolero's generators
```

## Contents

- [Install](#install)
- [Two kinds of theorem](#two-kinds-of-theorem)
- [Tactics](#tactics)
- [What a verdict means](#what-a-verdict-means)
- [Solana programs](#solana-programs)
- [The `cargo gentzen` command](#the-cargo-gentzen-command)
- [Repository layout](#repository-layout)
- [How this relates to Lean and TLA+](#how-this-relates-to-lean-and-tla)
- [Limits](#limits)

## Install

The crates are not published yet; depend on a checkout by path.

```toml
[dev-dependencies]
gentzen = { path = "../gentzen/crates/gentzen" }
# Only for theorems about Solana programs:
gentzen-solana = { path = "../gentzen/crates/solana" }

# Theorems and contracts mark Kani-only code with `cfg(kani)`; declare it to avoid a warning.
[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ["cfg(kani)"] }
```

```sh
cargo install --path crates/cargo-gentzen                    # the `cargo gentzen` command
cargo install --locked kani-verifier && cargo kani setup     # only for `bv_decide`, `induction` and `contract` proofs
cargo gentzen doctor                                         # checks that Kani can run here
```

## Two kinds of theorem

### A claim over all inputs

The function's arguments are the ∀ variables; it returns whether the claim holds. `assume(..)`
states a precondition and skips inputs that break it.

```rust
use gentzen::assume;

/// A transfer moves value between two balances without creating or destroying any.
#[gentzen::theorem(by = bv_decide)]
fn transfer_conserves(from: u64, to: u64, amt: u64) -> bool {
    transfer(from, to, amt).is_none_or(|(f, t)| f as u128 + t as u128 == from as u128 + to as u128)
}

/// A fee of at most 100% never exceeds the amount it is charged on.
#[gentzen::theorem(by = plausible)]
fn fee_never_exceeds_amount(amount: u64, bps: u16) -> bool {
    assume(bps <= 10_000);
    fee(amount, bps) <= amount
}
```

Your own types can be arguments too:

```rust
#[derive(Clone, Debug, gentzen::Arbitrary)]
struct Node { stake: u32, byzantine: bool }
```

The derive covers structs and enums without generic parameters, and needs no dependency on
bolero or Kani in your crate.

### A state machine

The function returns a `Spec`: a start state, the actions that change it, and what must hold.
The attribute names the tactic; the macro runs it.

```rust
use gentzen::{Spec, spec};

/// The vault never pays out more than it took in, whatever the order of calls.
#[gentzen::theorem(by = decide)]
fn vault_invariants() -> Spec<Vault> {
    spec(Vault::default())
        .action("deposit", [1, 5], Vault::deposit)        // tried with every listed argument
        .action("withdraw", [1, 5], Vault::withdraw)      // `Err` means "not enabled here"
        .theorem("no overdraft", |v| v.balance <= v.deposited)
        .step_theorem("withdrawals only shrink it", |before, label, after| {
            !label.starts_with("withdraw") || after.balance < before.balance
        })
        .reachable("can be filled", |_, _, v| v.balance == 20)
        .theorem("fees accrue to the treasury", |_| true)
        .sorry("fees are not modelled yet")
}
```

| Method | States |
|---|---|
| `.action(name, args, f)` | A step tried with every listed argument; `f` returns `()`, or a `Result` whose `Err` disables it |
| `.action_any(name, f)` | A step with any value of an `Arbitrary` argument; only random walks (`plausible`) can check it |
| `.theorem(name, \|state\| ..)` | Holds in every reachable state |
| `.step_theorem(name, \|before, label, after\| ..)` | Holds for every step, e.g. who may move funds |
| `.reachable(name, \|before, label, after\| ..)` | Some reachable step satisfies it, so the other theorems cannot hold vacuously |
| `.eventually(name, \|state\| ..)` | Every behavior from the start reaches such a state (TLA+ `<>p`); `decide` only |
| `.leads_to(name, \|state\| p, \|state\| q)` | Whenever `p` holds, `q` follows (TLA+ `p ~> q`); `decide` only |
| `.fair(action)` | Weak fairness for each argument of the action: a step that stays enabled is taken |
| `.strong_fair(action)` | Strong fairness for each argument: a step enabled again and again is taken |
| `.sorry(reason)` | Leaves the theorem before it unchecked on purpose; listed in the report |
| `.refines(name, model, \|state\| ..)` | Every step maps to a step of the model `Spec`, or to no change |
| `.trusting(what)` | Names what the actions rely on, shown with each verdict |

A state needs `Clone + Eq + Hash + Debug`, and `Eq` must compare everything that affects
behavior: two states that compare equal are explored once.

### Something good eventually happens

`.theorem` says nothing bad ever happens; liveness says something good eventually does:

```rust
spec(Table::<7>::new())
    .action("step", 0..7, Table::step)
    .strong_fair("step")                   // a step enabled again and again is eventually taken
    .eventually("someone eats", |s| s.philosophers.contains(&Eating))
    .leads_to("philosopher 0 never starves", |s| s.philosophers[0] == HasFirstFork,
              |s| s.philosophers[0] == Eating)
```

`decide` searches every reachable state, as TLC does, for a behavior that never gets there: a
state where no action is enabled, or a fair cycle. The counterexample ends with `↺ back to
step k`. Unlike plain TLA+, behaviors never stutter forever while an action is enabled; nothing
else is fair unless `.fair(..)` or `.strong_fair(..)` says so, and an always-enabled no-op can
loop forever. With no fairness, philosopher 2 can eat forever while philosopher 0 waits with
the forks in hand. Weak fairness (`.fair`) still lets philosopher 0 starve, because a neighbour
can take the fork back between its turns: its step is enabled again and again but never
continuously. Strong fairness forbids that, and the starvation theorem is checked.

### An invariant for every state, by induction

`decide` covers only the states its listed arguments reach. To prove theorems for every
reachable state and every argument, give one step over an `Arbitrary` action and use
`by = induction`:

```rust
use gentzen::{Inductive, inductive};

#[derive(Clone, Debug, gentzen::Arbitrary)]
enum VaultOp { Deposit(u8), Withdraw(u8) }

fn apply(vault: &mut Vault, op: VaultOp) -> Result<(), &'static str> {
    match op {
        VaultOp::Deposit(n) => vault.deposit(n),
        VaultOp::Withdraw(n) => vault.withdraw(n),
    }
}

/// The vault's invariants hold in every reachable state, for any amount, by induction.
#[gentzen::theorem(by = induction)]
fn vault_by_induction() -> Inductive<Vault, VaultOp> {
    inductive(Vault::default(), apply)
        .theorem("no overdraft", |v| v.balance <= v.deposited)
        .theorem("deposits capped", |v| v.deposited <= 20)
}
```

Kani proves the base case (every theorem holds at `init`) and the step (from any state where
all theorems hold, any enabled action keeps them), which together cover every reachable
state. State and action types must derive `gentzen::Arbitrary`: the proof trusts them to produce
every state and action. `cargo test` only samples random walks from `init`.

A refuted step is a **counterexample to induction**: a state where all theorems hold, and an
action that breaks one or panics. That state need not be reachable; if it is not, the theorems
are true but too weak, so add the missing fact as another theorem and rerun. The report prints
the Kani command that shows the state. Kani numbers the theorem that broke in source order,
e.g. `theorem 2 is not inductive`; it cannot print names.

### A real program refines a model

`decide` checks a compiled program only at the listed arguments; induction proves a plain Rust
model for every argument. `.refines` links the two: the program's start maps to the model's,
and every step maps to a model step or to no change. Then a state invariant proved of the
model holds of every program state `decide` checks, read through the abstraction. Liveness,
`reachable` and step theorems do not carry over, and the model must be the proved one: same
start, same step function.

```rust
// theorems/src/lamports.rs: `by = induction` proves conservation for any amount, from start().
spec(Accounts(..))                               // the real pinocchio_vault.so on an SVM
    .action("alice deposits", [1, 5], ..)
    .refines("moves lamports like the model", listed_lamport_model(&[1, 5]), move |s| Lamports {
        alice: s.get(&alice).lamports,
        bob: s.get(&bob).lamports,
        vault: s.get(&vault).lamports,
    })
```

A refuted refinement shows the program step the model does not allow.

### A function's contract

A contract states what a function needs and promises. Kani proves it once, and other proofs
can use the contract instead of the body:

```toml
[dependencies]
gentzen-macros = { path = "../gentzen/crates/macros" }   # compile-time only
```

```rust
#[gentzen_macros::contract(ensures(|result| match result {
    Some((f, t)) => *f == from - amt && *t == to + amt,
    None => amt > from || to.checked_add(amt).is_none(),
}))]
pub fn transfer(from: u64, to: u64, amt: u64) -> Option<(u64, u64)> { .. }

/// Paying and paying back the same amount restores both balances.
#[gentzen::theorem(by = bv_decide, uses = transfer)]
fn round_trip_restores(alice: u64, bob: u64, amt: u64) -> bool { .. }
```

The contract is its own theorem with tactic `contract`. Kani checks `requires` at every call of
the fn, in every proof, so give one only to a fn that is wrong outside it; a total fn like
`transfer` states both outcomes in `ensures`. With `uses = transfer`, Kani replaces each call
by the contract: it assumes `ensures` instead of running the body, so large programs prove
piece by piece. The proof row then also trusts "the contracts of transfer".
Arguments must be owned `Arbitrary` values; `ensures` sees them and `result`. The attribute
needs `gentzen-macros` as a normal dependency, but a normal build keeps only the fn: the
generated theorem is `#[cfg(test)]` and the Kani clauses are `cfg_attr(kani, ..)`, so `gentzen`
stays a dev-dependency.

## Tactics

| Tactic | For | Does | Verdict | Options |
|---|---|---|---|---|
| `bv_decide` | claims over inputs | Kani (CBMC) proves it for every bit pattern; `cargo test` only samples it | proved | — |
| `induction` | `Inductive` | Kani proves base case and step for every state and action; `cargo test` only samples walks | proved | — |
| `contract` | `#[gentzen::contract]` | Kani proves `requires` ⇒ `ensures` for every input; `cargo test` only samples | proved | — |
| `plausible` | claims over inputs | Random inputs with shrinking | sampled | `runs = 1_000` |
| `plausible` | specs | Random walks of random actions and arguments; not shrunk | sampled | `runs = 1_000`, `steps = 20` |
| `decide` | specs | Breadth-first search of every state reachable with the listed arguments; liveness searches the whole state graph for a fair cycle | checked | `depth = n` (not for liveness), `max_states = 1_000_000` |

Options follow the tactic in the attribute: `#[gentzen::theorem(by = decide, depth = 4)]`.
`description = ".."` overrides the description, which is otherwise the first paragraph of the
doc comment.

## What a verdict means

Each row reads `status · tactic · detail`, e.g. `✓ checked  decide  no overdraft (all 231 states …)`.

```text
proved   every case
checked  every case of a model you chose: a bug outside the listed arguments is invisible
sampled  some cases: a rare bug can slip through
sorry    no cases, on purpose, listed so it is not forgotten
```

| Status | Covers | Meaning | Produced by |
|---|---|---|---|
| **proved** | Every input or reachable state, or a witness path for `reachable` | A proof, given what it trusts | `bv_decide` and `induction` under Kani; `reachable` with a witness |
| **checked** | Every state of a finite model: the listed arguments, from the given start | Exhaustive for that model only | `decide` |
| **bounded** | Every state within `depth = n` actions; the bound was asked for | Exhaustive up to the bound | `decide` with `depth` |
| **sampled** | Random inputs or walks | Evidence, not proof | `plausible`; `bv_decide` and `induction` under `cargo test` |
| **sorry** | Nothing | Left unchecked on purpose | `.sorry(reason)` |
| **refuted** | — | A counterexample; for a spec, the shortest trace to it | any tactic |
| **unreachable** | — | A `reachable` theorem with no witness in the whole model | `decide` |
| **inconclusive** | — | The search or the solver ran out of budget | `decide`, Kani, `plausible` walks |
| **vacuous**, **error** | — | `assume` excluded every input, or the theorem itself failed | Kani; any |

Every passing row names what it **trusts**, like Lean's `#print axioms`: the tactic (Kani and
CBMC, the `decide` search, bolero's generators) and what the spec declared with `.trusting(..)`.
Nothing enforces that declaration; a spec that runs an SVM should say so.

## Solana programs

`gentzen-solana` runs instructions on a real SVM ([mollusk](https://github.com/anza-xyz/mollusk)),
so a theorem tests the compiled program, not a model of it. The state is every tracked account.
A shortened sketch; the full theorem is `theorems/src/solana/svm/pinocchio_vault.rs`.

```rust
use gentzen::{Spec, spec};
use gentzen_solana::{Account, Accounts, Svm, address, system_program};

#[gentzen::theorem(by = decide)]
fn only_the_owner_withdraws() -> Spec<Accounts> {
    let [alice, bob, vault, program] = ["alice", "bob", "vault", "vault_program"].map(address);
    let svm = Svm::default().program(&program, "pinocchio_vault").rent();
    spec(Accounts(vec![(alice, wallet), (bob, wallet), (vault, vault_account), system_program()]))
        .trusting(svm.trusted())
        .action("alice withdraws", [1, 5], svm.instruction(move |amt| withdraw(alice, true, amt)))
        .action("bob withdraws as alice", [1, 5], svm.instruction(move |amt| withdraw(alice, false, amt)))
        .step_theorem("only a signed alice takes from the vault", move |before, label, after| {
            after.get(&vault).lamports >= before.get(&vault).lamports
                || label.starts_with("alice withdraws(")
        })
        .reachable("alice can withdraw", |_, label, _| label.starts_with("alice withdraws("))
}
```

| API | Does |
|---|---|
| `address("alice")` | A fixed address that prints as `alice` in traces |
| `wallet(lamports)` | A plain account owned by the system program |
| `Svm::default().program(&id, "name")` | Loads `name.so` from `tests/fixtures`, `$SBF_OUT_DIR` or the working directory |
| `svm.instruction(\|arg\| ix)` | An action running one instruction; a failing instruction is not enabled |
| `svm.transaction(payer, \|arg\| vec![ix, ..])` | One transaction paid and signed by `payer`: all instructions apply or none |
| `.rent()` | Rejects a step that leaves an account rent-paying, by Agave's rule (with SIMD-0392) |
| `system_program()` | The system program's account, needed when a program calls it |
| `svm.trusted()` | "the mollusk SVM" and every loaded `.so`, for `.trusting(..)` |

Every account an instruction names must be tracked in `Accounts`, sysvars and called programs
included. Transactions pay no fees and have no compute limit.

Programs live in `theorems/solana-programs/<name>/`, each its own crate with a `no-entrypoint` feature
for importing its constants. After changing one, rebuild the fixtures the theorems load:

```sh
scripts/build-programs.sh
```

Keep `decide` models small: wallets with millions of lamports and 1-lamport actions make
millions of states. Give wallets just above their rent minimum, so rent bounds the space, and
use `plausible` with `action_any` for wide amounts.

## The `cargo gentzen` command

```text
cargo gentzen [--by TACTICS] [--timeout SECS] [FILTER]
cargo gentzen doctor
```

| | |
|---|---|
| `cargo gentzen` | Every theorem in every package that depends on gentzen, then Kani for `bv_decide` and `induction` |
| `--by decide,plausible` | Only theorems whose `by = ..` is listed; no solver |
| `--by bv_decide,induction` | Only Kani proofs; a missing Kani is an error |
| `--timeout SECS` | Kani limit per proof, default 300, `0` for none; a timeout is inconclusive |
| `FILTER` | Theorems whose name contains it, e.g. `alpenglow` or `package/module::fn` |
| `doctor` | Checks that Kani is installed and no parent `.cargo/config.toml` sets `build-std` |

A `--by` or filter that selects nothing fails rather than passing. `cargo gentzen` runs only
`#[gentzen::theorem]`s; plain `#[test]`s are left to `cargo test`.

## Repository layout

| Path | Contents |
|---|---|
| `crates/gentzen` | The crate to depend on: re-exports everything below and defines `bv_decide` |
| `crates/core` | `Spec`, theorems, verdicts and the report |
| `crates/decide`, `crates/plausible`, `crates/induction` | The tactics |
| `crates/macros` | `#[gentzen::theorem]` and `#[derive(gentzen::Arbitrary)]` |
| `crates/solana` | `gentzen-solana`: accounts, the SVM, rent |
| `crates/cargo-gentzen` | The `cargo gentzen` command |
| `theorems/` | Example theorems: transfers and fees, a vault, Solana's runtime, a pinocchio vault, Alpenglow's notarization safety |
| `scripts/build-programs.sh` | Builds `theorems/solana-programs/*` into `theorems/tests/fixtures` |

Each tactic's own regression tests live in its crate's `tests/`.

## How this relates to Lean and TLA+

gentzen borrows Lean 4's vocabulary, not its guarantees: Lean checks every proof in a small
kernel, gentzen trusts its tactics and says which ones in each row.

| gentzen | From | Difference |
|---|---|---|
| `theorem`, `by`, `sorry`, `∀` arguments, `assume` | Lean 4 | Same idea |
| `plausible` | Lean's Plausible | Same idea; spec walks are not shrunk |
| `bv_decide` | Lean's `bv_decide` | Lean re-checks an LRAT certificate; gentzen trusts Kani's verdict |
| `induction` | Lean's `induction`, on reachable states | Inductive invariants as in TLA+'s TLAPS proofs; Kani checks the step, no certificate |
| `decide` | Lean's `decide` by name, model checking in substance | A breadth-first search of a finite model, like TLA+'s TLC; reports `checked`, not `proved` |
| `Spec`, `.action`, `.theorem` | TLA+ `Init`/`Next` and invariants | |
| `.step_theorem` | TLA+ action properties | |
| `.eventually`, `.leads_to`, `.fair`, `.strong_fair` | TLA+ `<>`, `~>`, `WF` and `SF` | Checked like TLC, on the finite model |
| `.refines` | TLA+ refinement (`Spec => Model!Spec` with stuttering) | Checked on the states `decide` reaches, not proved for all |
| `#[gentzen::contract]`, `uses` | Verus/Prusti `requires`/`ensures`; Kani contracts | Proved by Kani; no proof certificate |
| `.reachable` | Existential reachability of a step | Proved by a witness path; the start state alone never counts |
| `.action_any` | Property-based state-machine testing | Random walks only |

## Limits

- **No proof certificates.** Kani's SAT result is trusted; Lean's `bv_decide` re-checks an LRAT
  certificate. Planned: CaDiCaL + cake_lpr behind `--certify` ([ROADMAP.md](ROADMAP.md)).
- **No Lean export.** Proving a theorem for every network size needs Lean or Verus. Planned:
  extract with Charon/Aeneas and report `sorry` until proved ([ROADMAP.md](ROADMAP.md)).
- **No account or CPI model for proofs.** Solana programs are checked on an SVM (`decide`,
  `plausible`); Kani cannot run the SVM, so `bv_decide` and `induction` cover Rust models only.
- **Liveness is checked on the finite model only**, under weak or strong fairness, and
  `plausible` cannot check liveness.
- **Induction is over reachable states only** (`by = induction`). There is no induction over
  structure or size: the Alpenglow theorems are sampled where Lean proves them for every network.
- **`checked` is only as wide as its arguments.** A bug at an amount the model never lists is
  invisible to `decide`; pair it with a `plausible` spec over `action_any`.
- **The trust base is declared by hand**, and the committed `.so` files are tested as built:
  rebuild them after changing a program.
- **Kani can be slow** on wide multiplication and division; `--timeout` turns a stuck proof
  into `inconclusive` instead of a hang.
