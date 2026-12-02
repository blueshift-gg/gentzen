# Roadmap

Planned work, with enough design to start. Done work is in the README.

## Proof certificates for Kani proofs

Today a Kani `proved` trusts the SAT solver. Lean's `bv_decide` instead re-checks an LRAT
certificate in a verified checker. Do the same for the SAT step.

| Piece | Plan |
|---|---|
| Opt-in | `cargo gentzen --certify`; rows then read `proved … SAT step certified (cake_lpr)` |
| Solver hook | Kani `--solver bin=<wrapper>`: CBMC writes DIMACS and runs the wrapper on it, expecting `s SATISFIABLE` + `v` lines or `s UNSATISFIABLE` (check CBMC's external-solver protocol for the Kani version in use) |
| Wrapper | A hidden `cargo gentzen certify-solver <cnf>` subcommand: run `cadical --lrat <cnf> <proof>`. On UNSAT, run `cake_lpr <cnf> <proof>` and print `s UNSATISFIABLE` only if it reports `s VERIFIED UNSAT`; otherwise print `s UNKNOWN` so the proof fails. Pass SAT results through |
| Report | The wrapper appends `certified` or `uncertified` per call to `$GENTZEN_REPORT/certs.tsv`. Run Kani with `--jobs 1` under `--certify` so calls line up with the `Checking harness` order |
| Discovery | `cadical` on `PATH`; `cake_lpr` from `PATH` or `GENTZEN_CAKE_LPR`; `cargo gentzen doctor` checks both and that CaDiCaL supports `--lrat` (≥ 2.0) |
| Tests | Parse the wrapper's output, and one end-to-end run on the `transfer` contract |
| Still trusted | Kani's translation of MIR and CBMC's encoding to CNF; the report must keep saying so |

Installed here: CaDiCaL 3.1.0 (`/opt/homebrew/bin`), cake_lpr (`~/src/cake_lpr/cake_lpr`).

## Lean export through Charon and Aeneas

Proofs for every size N (Alpenglow for any network, philosophers for any table) need Lean.
Extract the Rust under test, state the theorem in Lean, and report `sorry` until someone
proves it.

| Piece | Plan |
|---|---|
| Opt-in | `cargo gentzen lean [FILTER]`, for `fn t(args) -> bool` theorems; specs hold closures and cannot be extracted |
| Extract | `charon cargo --preset=aeneas` in the package gives `<crate>.llbc`; `aeneas -backend lean <crate>.llbc -dest lean/` gives `Types.lean` and `Funs.lean` on the Aeneas Lean library |
| Statement | Generate `lean/Theorems.lean`: for each claim `t`, `theorem t_holds (a : U64) … : t a = ok true := by sorry`, with the argument types from the extracted signature |
| Project | Scaffold `lean/lakefile` once, with the Aeneas library as a Lake dependency; later runs re-extract `Types`/`Funs` and never touch user proofs in `Theorems.lean` |
| Verdict | `lake build`: a theorem whose proof has no `sorry` (and builds) is `proved; trusts the Lean kernel, Aeneas and Charon`; otherwise it stays `sorry` |
| Limits | Aeneas covers safe Rust: no `unsafe`, limited closures and trait objects, and loops become recursion. Any-N theorems need their model as plain functions over a size parameter |

Installed here: Charon (`~/src/charon/bin/charon`). Aeneas is cloned at `~/src/aeneas` but not
built yet: run `make -C ~/src/aeneas setup-charon && make -C ~/src/aeneas`.

## Later

| Item | Idea |
|---|---|
| Solana account and CPI models for Kani | Run `induction`/`bv_decide` on a program's processor fn natively (`no-entrypoint`), with `Arbitrary` account infos and CPI stubs that `.trusting(..)` records |
| Vault `Initialize` / PDA | Replace the fabricated vault start state with an initialize instruction and a PDA |
| Any N without Lean | A `proved for N ≤ k` verdict: run a spec theorem for each size up to `k` |
