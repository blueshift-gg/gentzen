# Tactics

A tactic is how a theorem gets checked. Which tactics apply depends on what the theorem is about.

## 1. Claims over arguments: `fn t(x: u8, y: u8) { assert!(..) }`

| Tactic | How it works | Proof? |
|---|---|---|
| `plausible` | Tries ~1000 random inputs; on failure, shrinks to a smaller failing input. | No, evidence |
| `fuzz` | Like `plausible`, but under `cargo gentzen` libFuzzer steers inputs toward new code paths for `--fuzz-time`. | No |
| `exhaust` | Tries every input in the `#[gentzen::range]`s. | Yes, within the ranges |
| `bv_decide` | Kani turns the code into a formula; a SAT solver checks all inputs at once. `cargo test` only samples. | Yes, under Kani |
| `contract` | Same engine as `bv_decide`, for `#[gentzen::contract]`: every input meeting `requires` meets `ensures`. | Yes, under Kani |

## 2. State machines: `Spec` / `Inductive` (init + actions + theorems)

| Tactic | How it works | Proof? |
|---|---|---|
| `decide` | Breadth-first search over every reachable state, checking theorems at each. Liveness ("eventually X") searches the state graph for a loop or dead end that never reaches X. Gives up after 1M states. | Yes, if the search finishes |
| `plausible` | ~1000 random walks of ~20 steps from `init`. | No |
| `induction` | No exploration. Kani checks that the theorems hold at `init`, and that one step from any state where they all hold keeps them. Works on huge or infinite state spaces. | Yes, under Kani |

### How `induction` proves

Let `Inv(s)` be all `.theorem(..)` predicates ANDed together.

```
init ──────────────────────────────▶ Inv      (base: each theorem holds at init)
any s, Inv(s), step(s, a) enabled ──▶ Inv(s')  (step: each theorem still holds)
⇒ Inv holds in every reachable state
```

The step starts from any state Kani can build, not only reachable ones. A failure may therefore
show an unreachable state: `Inv` is too weak to carry through a step. Strengthen it by adding
helper theorems, since all are assumed together. Trusts Kani, CBMC and the `Arbitrary` of state
and action. `cargo test` only samples random walks from `init`.

## 3. Threads: `fn t() { thread::spawn(..); assert!(..) }`

| Tactic | How it works | Proof? |
|---|---|---|
| `interleave` | Runs the threads in every possible order, one step at a time (shuttle, depth first). | Yes, up to the execution limit; no weak memory orderings |
| `schedule` | Random thread orders, biased toward few preemptions, where most bugs are. | No |

## Choosing

```
small input / state space    → exhaust / decide      (try everything)
large but arithmetic         → bv_decide / contract  (solver)
infinite state machine       → induction             (solver + invariant)
too big for the above        → plausible / fuzz      (random, finds bugs fast)
threads                      → interleave / schedule
```
