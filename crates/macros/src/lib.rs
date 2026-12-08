//! Attribute macros for gentzen.

mod arbitrary;
mod contract;
mod invariant;
mod laws;
mod theorem;

use proc_macro::TokenStream;
use proc_macro_crate::{FoundCrate, crate_name};

/// Marks a theorem and names its tactic. `cargo gentzen` runs every theorem and nothing else.
///
/// ```ignore
/// #[gentzen::theorem(by = decide, depth = 4)]        // a spec: every reachable state
/// fn vault_invariants() -> Spec<Vault> { spec(..).action(..).theorem(..) }
///
/// #[gentzen::theorem(by = bv_decide)]                // arguments are ∀ variables
/// fn conserves(a: u64, b: u64) -> bool { .. }
///
/// #[gentzen::theorem(by = plausible, runs = 5_000)]  // options: `plausible().runs(5_000)`
/// fn monotonic(a: u64, b: u64) -> bool { .. }
///
/// #[gentzen::theorem(by = plausible, steps = 30)]    // a spec by random walks, for `action_any`
/// fn any_amount() -> Spec<Vault> { .. }
///
/// #[gentzen::theorem(by = induction)]                // every reachable state, by induction
/// fn vault() -> Inductive<Vault, Op> { inductive(..).theorem(..) }
///
/// #[gentzen::theorem(by = interleave)]               // threads: every interleaving
/// fn no_lost_update() { .. thread::spawn(..) .. assert_eq!(..) }
/// ```
///
/// - `#[gentzen::range(1..=12_289)] a: u16` restricts an argument: an `assume` for every tactic,
///   and the range `plausible` draws from. The range has the argument's type and may not use other
///   arguments.
/// - `by = exhaust` checks every input in the product of the arguments' ranges: a proof by
///   exhaustion, for domains too small to need a solver (`#[gentzen::range]` on every argument).
/// - `by = bv_decide` and `by = induction` also make the theorem a Kani proof; `unwind = 50` bounds
///   its loops; a bound too low leaves the proof inconclusive, not refuted.
/// - The report describes it with `description = ".."`, else the doc comment's first paragraph.
/// - The fn stays as written; a generated test, named after the tactic, calls it.
#[proc_macro_attribute]
pub fn theorem(attr: TokenStream, item: TokenStream) -> TokenStream {
    theorem::expand(attr, item)
}

/// Restricts one argument of a `#[gentzen::theorem]`, which consumes it; anywhere else it is an
/// error.
#[proc_macro_attribute]
pub fn range(_attr: TokenStream, _item: TokenStream) -> TokenStream {
    error(
        "`#[gentzen::range(..)]` goes on an argument of a `#[gentzen::theorem]` fn: `fn t(#[gentzen::range(1..=9)] a: u8)`",
    )
}

/// States a function's contract and makes it a theorem with tactic `contract`: Kani proves
/// that every input meeting `requires` gives a result meeting `ensures`; `cargo test` samples.
///
/// On production code, depend on `gentzen-macros` (compile-time only) and write
/// `#[gentzen_macros::contract(..)]`; a normal build keeps only the fn.
///
/// ```ignore
/// #[gentzen_macros::contract(
///     requires(divisor != 0),
///     ensures(|result| *result <= amount),
/// )]
/// pub fn share(amount: u64, divisor: u64) -> u64 { amount / divisor }
/// ```
///
/// Kani checks `requires` at every call, in every proof: give it only to a fn that is wrong
/// outside it. Arguments must be owned `Arbitrary` values; `ensures` sees them and `result`.
#[proc_macro_attribute]
pub fn contract(attr: TokenStream, item: TokenStream) -> TokenStream {
    match contract::expand(attr.into(), item.into()) {
        Ok(tokens) => tokens.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Turns `#[gentzen::invariant(cond)]` on the fn's loops into Kani loop invariants, so Kani proves
/// each loop for any number of iterations instead of unrolling it; other builds drop them.
/// `#[contract]` and `#[theorem]` do the same, so their fns need no `#[invariants]`.
///
/// ```ignore
/// #[gentzen_macros::invariants]
/// pub fn total(amounts: &[u8]) -> u32 {
///     let (mut i, mut sum) = (0, 0u32);
///     #[gentzen::invariant(i <= amounts.len() && sum <= 255 * i as u32)]
///     while i < amounts.len() { sum += u32::from(amounts[i]); i += 1; }
///     sum
/// }
/// ```
///
/// Partial correctness: Kani does not check that the loop ends. `for` works only over iterators
/// Kani supports. Kani needs `#![cfg_attr(kani, feature(stmt_expr_attributes, proc_macro_hygiene))]`
/// at the root of the crate with the loops.
#[proc_macro_attribute]
pub fn invariants(attr: TokenStream, item: TokenStream) -> TokenStream {
    if !attr.is_empty() {
        return error(
            "`#[invariants]` takes no arguments; put `#[gentzen::invariant(..)]` on each loop",
        );
    }
    let mut function = syn::parse_macro_input!(item as syn::ItemFn);
    match invariant::rewrite(&mut function.block) {
        Ok(()) => quote::quote!(#function).into(),
        Err(err) => err.to_compile_error().into(),
    }
}

/// Lets a type be a theorem argument: random values for `plausible`, symbolic ones under Kani.
///
/// ```ignore
/// #[derive(Clone, Debug, gentzen::Arbitrary)]
/// struct Node { stake: u32, byzantine: bool }
/// ```
///
/// Structs and enums without generic parameters; every field must be `Arbitrary` too.
#[proc_macro_derive(Arbitrary)]
pub fn derive_arbitrary(item: TokenStream) -> TokenStream {
    arbitrary::expand(item)
}

/// Makes the laws std's maps, sets and sorts assume of your impls into theorems, in a test-only
/// module `<Type>_laws`: `eq`, `ord`, `hash` (`==` values hash the same) and `clone`.
///
/// ```ignore
/// #[derive(Clone, Debug, gentzen::Arbitrary)]
/// #[gentzen::laws(eq, ord, hash)]                    // `by = plausible` unless a `by = ..` follows
/// struct Fraction { num: u8, den: NonZeroU8 }
/// ```
///
/// Worth it for hand-written `PartialEq`, `Ord` or `Hash`; std's derives obey the laws already.
/// Random values are rarely `==`: sample many `runs`, or prove with `by = bv_decide`.
#[proc_macro_attribute]
pub fn laws(attr: TokenStream, item: TokenStream) -> TokenStream {
    laws::expand(attr, item)
}

/// How the consumer names the gentzen crate.
pub(crate) fn gentzen_path() -> String {
    match crate_name("gentzen") {
        Ok(FoundCrate::Name(renamed)) => format!("::{renamed}"),
        Ok(FoundCrate::Itself) => "crate".to_owned(),
        Err(_) => "::gentzen".to_owned(),
    }
}

pub(crate) fn error(message: &str) -> TokenStream {
    format!("compile_error!({message:?});")
        .parse()
        .expect("compile_error parses")
}
