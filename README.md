# gentzen

State theorems about Rust and Solana programs, name a tactic for each, and get one report of
what is proved, checked, sampled or refuted: `cargo gentzen` in a crate that uses it.

```rust
#[gentzen::theorem(by = bv_decide)]          // every input, by Kani
fn transfer_conserves(from: u64, to: u64, amt: u64) -> bool { .. }

#[gentzen::theorem(by = decide)]             // every reachable state of a finite model
fn only_the_owner_withdraws() -> Spec<Accounts> {
    check(accounts)
        .trusting(svm.trusted())
        .action("alice withdraws", [1, 5], svm.instruction(withdraw))
        .step_theorem("only a signed alice takes from the vault", |before, label, after| ..)
        .reachable("alice can withdraw", |_, label, _| ..)
}
```

## What a verdict means

| Status | Meaning |
|---|---|
| proved | Every input (`bv_decide`, by Kani), or a witness path for `reachable` |
| checked | Every state of a finite model: the listed action arguments, from the given start |
| sampled | Random inputs or walks found no counterexample; evidence, not proof |
| bounded | Every state within `depth = n` actions; the bound was asked for |
| sorry | Left unchecked on purpose |
| refuted, unreachable, inconclusive, vacuous, error | Failed, with a trace where there is one |

Each passing row also names what it **trusts**, like Lean's `#print axioms`: the tactic (Kani
and CBMC, the `decide` search, bolero's generators) and what the spec declares with
`.trusting(svm.trusted())`: the mollusk SVM and the `.so` files under test. Unlike Lean,
nothing enforces that declaration.

## Where the ideas come from

gentzen uses Lean 4's vocabulary but not its guarantees: Lean checks every proof in a small
kernel, gentzen trusts its tactics.

| gentzen | From | Difference |
|---|---|---|
| `theorem`, `by`, `sorry`, `∀` arguments, `assume` | Lean 4 | Same idea |
| `plausible` | Lean's Plausible | Same idea; spec walks are not shrunk |
| `bv_decide` | Lean's `bv_decide` | Lean re-checks an LRAT certificate; gentzen trusts Kani's verdict |
| `decide` | Lean's `decide` by name, model checking in substance | A breadth-first search of a finite model, like TLA+'s TLC; reports `checked`, not `proved` |
| `Spec`, `.action`, `.theorem` | TLA+ `Init`/`Next` and invariants | |
| `.step_theorem` | TLA+ action properties | |
| `.reachable` | Existential reachability of a step: some reachable `(before, label, after)` satisfies it | Proved by a witness path; the start state alone never counts |
| `.action_any` | Property-based state-machine testing | Random walks only |

There is no induction: a theorem holds for the model or inputs it names, not for every size.
