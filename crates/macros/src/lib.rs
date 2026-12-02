//! Attribute macros for gentzen.

use proc_macro::{Delimiter, Spacing, TokenStream, TokenTree};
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
/// ```
///
/// - `by = bv_decide` and `by = induction` also make the theorem a Kani proof.
/// - The report describes it with `description = ".."`, else the doc comment's first paragraph.
/// - The fn stays as written; a generated test, named after the tactic, calls it.
#[proc_macro_attribute]
pub fn theorem(attr: TokenStream, item: TokenStream) -> TokenStream {
    let Settings {
        tactic,
        uses,
        options,
        description,
    } = match settings(attr) {
        Ok(settings) => settings,
        Err(message) => return error(message),
    };
    let tokens: Vec<TokenTree> = item.into_iter().collect();
    let found = tokens.windows(4).find_map(|window| match window {
        [
            TokenTree::Ident(kw),
            TokenTree::Ident(name),
            TokenTree::Group(params),
            after,
        ] if kw.to_string() == "fn" && params.delimiter() == Delimiter::Parenthesis => {
            let returns = matches!(after, TokenTree::Punct(arrow) if arrow.as_char() == '-');
            Some((name.to_string(), !params.stream().is_empty(), returns))
        }
        _ => None,
    });
    let Some((name, has_args, returns)) = found else {
        return error("`#[gentzen::theorem]` goes on a non-generic `fn`");
    };
    let attrs = outer_attributes(&tokens);
    if attrs.iter().any(|attr| attr.name == "should_panic") {
        return error("a theorem must hold; test expected failures with a plain `#[test]`");
    }
    let gentzen = gentzen_path();
    let Some(tactic) = tactic else {
        return error(
            "a theorem names its tactic: `by = decide` for a spec, `by = plausible` or `bv_decide` for ∀ arguments, `by = induction` for an `Inductive`",
        );
    };
    // `cargo gentzen` reads the tactic back from the test name, up to the first `__`.
    let named = tactic.trim_start_matches("r#");
    if named.contains("__") || named.ends_with('_') {
        return error("a tactic name cannot contain `__` or end in `_`");
    }
    // gentzen's own tactics need no import; options are builder calls.
    let path = if matches!(named, "decide" | "bv_decide" | "plausible" | "induction") {
        format!("{gentzen}::")
    } else {
        String::new()
    };
    let by = format!("{path}{tactic}(){options}");
    let run = match (has_args, named) {
        (true, "decide") => {
            return error(
                "`decide` checks a spec: drop the arguments and return `Spec<S>` from `spec(..)`",
            );
        }
        (true, "induction") => {
            return error(
                "`induction` proves an `Inductive`: drop the arguments and return `Inductive<S, A>` from `inductive(..)`",
            );
        }
        (false, "bv_decide") => {
            return error(
                "`bv_decide` proves a claim over arguments; add the ∀ variables as fn arguments, or use `by = decide` or `plausible` for a spec",
            );
        }
        (false, "induction") if !returns => {
            return error(
                "an induction theorem returns its `Inductive`: `fn t() -> Inductive<S, A> { inductive(init, step).theorem(..) }`",
            );
        }
        (false, _) if !returns => {
            return error(
                "a spec theorem returns its spec: `fn t() -> Spec<S> { spec(..).action(..).theorem(..) }`, without `.run()`",
            );
        }
        // `Inductive::by` checks it in full; there is no `.run()`.
        (false, "induction") => format!("|| {name}().by({by})"),
        (true, _) => format!("|| {gentzen}::forall({name}).by({by})"),
        (false, _) => format!("|| {name}().by({by}).run()"),
    };
    if named == "contract" {
        return error(
            "a contract goes on the fn itself: `#[gentzen::contract(requires(..), ensures(..))]`",
        );
    }
    let proves = matches!(named, "bv_decide" | "induction");
    if !uses.is_empty() && !proves {
        return error(
            "`uses` swaps a fn for its proved contract in Kani proofs: `by = bv_decide` or `induction`",
        );
    }
    // Kani replaces each call with the contract, which `cargo gentzen` names in the trust base.
    let stubs: String = uses
        .iter()
        .map(|function| format!("#[cfg_attr(kani, kani::stub_verified({function}))]"))
        .collect();
    let kani = if proves {
        format!("#[cfg_attr(kani, kani::proof)] {stubs}")
    } else {
        String::new()
    };
    let uses = uses.join(", ");
    // Kani builds only what it proves, so theorems may use crates it cannot compile (an SVM, say).
    let gate = if kani.is_empty() {
        "#[cfg(not(kani))]"
    } else {
        ""
    };
    // `cfg` goes on both; test-only attributes (`ignore`, Kani's `unwind`, ..) move to the test.
    let for_test: String = attrs
        .iter()
        .filter(|attr| attr.to_test)
        .map(|attr| attr.text.as_str())
        .collect();
    let moved: Vec<usize> = attrs
        .iter()
        .filter(|attr| attr.to_test && !attr.name.starts_with("cfg"))
        .map(|a| a.at)
        .collect();
    let marked = name.trim_start_matches("r#");
    // Else the `///` comment describes it; each of its lines is its own `#[doc]`.
    let doc: Vec<String> = attrs.iter().filter_map(|attr| attr.doc.clone()).collect();
    let doc = description.unwrap_or_else(|| format!("concat!({})", doc.join(", \"\\n\", ")));
    // `cargo gentzen` runs only tests with this prefix and selects `--by` from the tactic after it;
    // both must match `THEOREM_MARKER` and `split_marked` there.
    let test = format!(
        "#[test] {gate} {kani} {for_test} #[allow(non_snake_case)]
        fn __gentzen_theorem_{named}__{marked}() {{
            {gentzen}::run_theorem(env!(\"CARGO_PKG_NAME\"), concat!(module_path!(), \"::{marked}\"), {doc}, {uses:?}, {run})
        }}"
    );
    let mut out: TokenStream = format!("{gate} #[cfg_attr(not(test), allow(dead_code))]")
        .parse()
        .expect("attrs parse");
    let kept = tokens
        .into_iter()
        .enumerate()
        .filter(|(at, _)| !moved.iter().any(|m| *at == *m || *at == m + 1));
    out.extend(kept.map(|(_, token)| token));
    out.extend(test.parse::<TokenStream>().expect("generated test parses"));
    out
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
    match contract_impl(attr.into(), item.into()) {
        Ok(tokens) => tokens.into(),
        Err(err) => err.to_compile_error().into(),
    }
}

fn contract_impl(
    attr: proc_macro2::TokenStream,
    item: proc_macro2::TokenStream,
) -> syn::Result<proc_macro2::TokenStream> {
    use syn::parse::Parser;
    let fail = |at: &dyn quote::ToTokens, message: &str| Err(syn::Error::new_spanned(at, message));
    let clauses =
        syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated.parse2(attr)?;
    let mut function: syn::ItemFn = syn::parse2(item)?;
    if !function.sig.generics.params.is_empty() {
        return fail(
            &function.sig.generics,
            "a contract goes on a non-generic fn",
        );
    }
    let returns: syn::Type = match &function.sig.output {
        syn::ReturnType::Type(_, ty) => (**ty).clone(),
        syn::ReturnType::Default => syn::parse_quote!(()),
    };
    let (mut requires, mut ensures) = (Vec::<syn::Expr>::new(), Vec::<syn::ExprClosure>::new());
    for clause in &clauses {
        let syn::Meta::List(list) = clause else {
            return fail(clause, "expected `requires(..)` or `ensures(|result| ..)`");
        };
        if list.path.is_ident("requires") {
            requires.push(syn::parse2(list.tokens.clone())?);
        } else if list.path.is_ident("ensures") {
            let mut closure: syn::ExprClosure = syn::parse2(list.tokens.clone())?;
            if closure.inputs.len() != 1 {
                return fail(&closure, "`ensures` takes one argument: `|result| ..`");
            }
            // Kani needs the closure typed; the signature already says what `result` is.
            if !matches!(closure.inputs[0], syn::Pat::Type(_)) {
                closure.inputs[0] = syn::Pat::Type(syn::PatType {
                    attrs: Vec::new(),
                    pat: Box::new(closure.inputs[0].clone()),
                    colon_token: Default::default(),
                    ty: syn::parse_quote!(&#returns),
                });
            }
            ensures.push(closure);
        } else {
            return fail(clause, "expected `requires(..)` or `ensures(|result| ..)`");
        }
    }
    if clauses.is_empty() {
        return fail(
            &function.sig,
            "a contract needs `requires(..)` or `ensures(..)`",
        );
    }
    if function.sig.inputs.is_empty() {
        return fail(
            &function.sig,
            "a contract needs an argument to quantify over",
        );
    }
    let mut args = Vec::new();
    for input in &function.sig.inputs {
        let syn::FnArg::Typed(typed) = input else {
            return fail(input, "a contract goes on a free fn, not a method");
        };
        let syn::Pat::Ident(name) = &*typed.pat else {
            return fail(typed, "contract arguments need plain names");
        };
        if matches!(*typed.ty, syn::Type::Reference(_)) {
            return fail(
                typed,
                "contract arguments must be owned: no input can be generated for a reference",
            );
        }
        args.push((name.ident.clone(), (*typed.ty).clone()));
    }
    let name = function.sig.ident.clone();
    let gentzen: proc_macro2::TokenStream = gentzen_path().parse().expect("a path parses");
    for clause in &requires {
        function
            .attrs
            .push(syn::parse_quote!(#[cfg_attr(kani, kani::requires(#clause))]));
    }
    for clause in &ensures {
        function
            .attrs
            .push(syn::parse_quote!(#[cfg_attr(kani, kani::ensures(#clause))]));
    }
    let docs: Vec<String> = function
        .attrs
        .iter()
        .filter_map(|attr| match &attr.meta {
            syn::Meta::NameValue(doc) if doc.path.is_ident("doc") => match &doc.value {
                syn::Expr::Lit(syn::ExprLit {
                    lit: syn::Lit::Str(text),
                    ..
                }) => Some(text.value()),
                _ => None,
            },
            _ => None,
        })
        .collect();
    let doc = docs.join("\n");
    let (names, types): (Vec<_>, Vec<_>) = args.into_iter().unzip();
    // The theorem exists exactly when the fn does.
    let cfgs: Vec<&syn::Attribute> = function
        .attrs
        .iter()
        .filter(|attr| attr.path().is_ident("cfg"))
        .collect();
    let test = quote::format_ident!("__gentzen_theorem_contract__{}", name);
    let path = format!("::{name}");
    Ok(quote::quote! {
        #function

        // The theorem name tells `cargo gentzen` the tactic, as `#[gentzen::theorem]` does.
        #[cfg(test)]
        #(#cfgs)*
        #[test]
        #[cfg_attr(kani, kani::proof_for_contract(#name))]
        #[allow(non_snake_case)]
        fn #test() {
            // Kani checks the clauses itself on symbolic inputs, passed uncopied: a custom
            // `Clone` could narrow them. The cover fails if `requires` admits no input.
            #[cfg(kani)]
            {
                let _ = #name(#(kani::any::<#types>()),*);
                kani::cover!(true, "assume admits at least one input");
            }
            #[cfg(not(kani))]
            #gentzen::run_theorem(env!("CARGO_PKG_NAME"), concat!(module_path!(), #path), #doc, "", || {
                #gentzen::forall(|#(#names: #types),*| {
                    #gentzen::assume(true #(&& (#requires))*);
                    let __gentzen_result = #name(#(::core::clone::Clone::clone(&#names)),*);
                    true #(&& (#ensures)(&__gentzen_result))*
                })
                .by(#gentzen::contract())
            })
        }
    })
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
    let input = syn::parse_macro_input!(item as syn::DeriveInput);
    let name = &input.ident;
    if !input.generics.params.is_empty() {
        return error("`gentzen::Arbitrary` derives only for types without generic parameters");
    }
    let gentzen: proc_macro2::TokenStream = gentzen_path().parse().expect("path parses");
    let private = quote::quote!(#gentzen::__private);
    // One expression per field, from `bolero` (random) or `kani` (symbolic).
    type Tokens = proc_macro2::TokenStream;
    let build = |path: &Tokens, fields: &syn::Fields, field: &Tokens| match fields {
        syn::Fields::Named(named) => {
            let names = named.named.iter().map(|f| &f.ident);
            quote::quote!(#path { #(#names: #field,)* })
        }
        syn::Fields::Unnamed(unnamed) => {
            let values = unnamed.unnamed.iter().map(|_| field);
            quote::quote!(#path (#(#values,)*))
        }
        syn::Fields::Unit => quote::quote!(#path),
    };
    let random = quote::quote!(__driver.produce()?);
    let symbolic = quote::quote!(#private::kani::any());
    let (generate, any) = match &input.data {
        syn::Data::Struct(data) => {
            let this = quote::quote!(Self);
            let random = build(&this, &data.fields, &random);
            (
                quote::quote!(Some(#random)),
                build(&this, &data.fields, &symbolic),
            )
        }
        syn::Data::Enum(data) if !data.variants.is_empty() => {
            let count = data.variants.len();
            let variants: Vec<_> = data
                .variants
                .iter()
                .map(|v| {
                    let ident = &v.ident;
                    let path = quote::quote!(Self::#ident);
                    (
                        build(&path, &v.fields, &random),
                        build(&path, &v.fields, &symbolic),
                    )
                })
                .collect();
            let at = 0..count;
            let random = variants.iter().map(|(random, _)| random);
            // Every index past the last variant picks it, so no `kani::assume` is needed.
            let last = count - 1;
            let picks = (0..last).map(|i| quote::quote!(#i));
            let symbolic: Vec<_> = variants.iter().map(|(_, symbolic)| symbolic).collect();
            let (init, tail) = symbolic.split_at(last);
            (
                quote::quote!(match __driver.gen_variant(#count, 0)? {
                    #(#at => Some(#random),)*
                    _ => None,
                }),
                quote::quote!(match #private::kani::any::<usize>() {
                    #(#picks => #init,)*
                    _ => #(#tail)*,
                }),
            )
        }
        _ => return error("`gentzen::Arbitrary` derives only for structs and non-empty enums"),
    };
    // shortcut: no depth guard, so a recursive type can overflow the stack; add bolero's
    // `enter_product`/`enter_sum` if gentzen ever generates trees.
    quote::quote! {
        impl #private::TypeGenerator for #name {
            fn generate<D: #private::Driver>(__driver: &mut D) -> Option<Self> {
                #generate
            }
        }
        #private::if_kani! {
            impl #private::kani::Arbitrary for #name {
                fn any() -> Self {
                    #any
                }
            }
        }
    }
    .into()
}

/// How the consumer names the gentzen crate.
fn gentzen_path() -> String {
    match crate_name("gentzen") {
        Ok(FoundCrate::Name(renamed)) => format!("::{renamed}"),
        Ok(FoundCrate::Itself) => "crate".to_owned(),
        Err(_) => "::gentzen".to_owned(),
    }
}

struct Settings {
    tactic: Option<String>,
    /// Functions whose proved contract a Kani proof uses instead of their body.
    uses: Vec<String>,
    /// `.key(value)` builder calls on the tactic.
    options: String,
    /// A string literal.
    description: Option<String>,
}

/// `key = value, ..`: `by` names the tactic, `description` is a string, any other key is an option.
fn settings(attr: TokenStream) -> Result<Settings, &'static str> {
    let mut tokens: Vec<TokenTree> = attr.into_iter().collect();
    if matches!(tokens.last(), Some(TokenTree::Punct(comma)) if comma.as_char() == ',') {
        tokens.pop();
        if tokens.is_empty() {
            return Err("expected `key = value`, e.g. `by = plausible, runs = 5_000`");
        }
    }
    let mut settings = Settings {
        tactic: None,
        uses: Vec::new(),
        options: String::new(),
        description: None,
    };
    // A setting starts at `, key =`; other commas belong to a value (`|a, b| ..`, `f::<A, B>()`).
    let starts = |at: usize| match &tokens[at..] {
        [
            TokenTree::Punct(comma),
            TokenTree::Ident(_),
            TokenTree::Punct(eq),
            ..,
        ] => comma.as_char() == ',' && eq.as_char() == '=' && eq.spacing() == Spacing::Alone,
        _ => false,
    };
    let mut bounds: Vec<usize> = (0..tokens.len()).filter(|at| starts(*at)).collect();
    if !tokens.is_empty() {
        bounds.push(tokens.len());
    }
    let mut from = 0;
    for to in bounds {
        let item = &tokens[from..to];
        from = to + 1;
        let [TokenTree::Ident(key), TokenTree::Punct(eq), value @ ..] = item else {
            return Err("expected `key = value`, e.g. `by = plausible, runs = 5_000`");
        };
        match (key.to_string().as_str(), value) {
            (_, _) if eq.as_char() != '=' || eq.spacing() != Spacing::Alone => {
                return Err("expected `key = value`, e.g. `by = plausible, runs = 5_000`");
            }
            (_, []) => return Err("a setting needs a value after `=`"),
            ("by", [TokenTree::Ident(tactic)]) if settings.tactic.is_none() => {
                settings.tactic = Some(tactic.to_string())
            }
            ("by", [TokenTree::Ident(_)]) => return Err("`by` is given twice"),
            ("by", _) => {
                return Err("`by` takes a tactic name; its options follow as `key = value`");
            }
            ("description", [TokenTree::Literal(text)]) if settings.description.is_none() => {
                settings.description = Some(text.to_string());
            }
            ("description", [TokenTree::Literal(_)]) => return Err("`description` is given twice"),
            ("description", _) => return Err("`description` takes a string literal"),
            ("uses", [TokenTree::Ident(function)]) => settings.uses.push(function.to_string()),
            ("uses", _) => {
                return Err(
                    "`uses` names one fn with a `#[gentzen::contract]`; repeat it for more",
                );
            }
            (key, value) => {
                // `runs = 5, seed 3`: a comma then a bare word is a setting missing its `=`.
                let missing_eq = value.windows(2).enumerate().any(|(at, pair)| match pair {
                    [TokenTree::Punct(comma), TokenTree::Ident(_)] if comma.as_char() == ',' => {
                        matches!(
                            value.get(at + 2),
                            None | Some(TokenTree::Literal(_) | TokenTree::Ident(_))
                        )
                    }
                    _ => false,
                });
                if missing_eq {
                    return Err("expected `key = value` after `,`, e.g. `runs = 5_000, seed = 7`");
                }
                let value: TokenStream = value.iter().cloned().collect();
                settings.options.push_str(&format!(".{key}({value})"));
            }
        }
    }
    Ok(settings)
}

struct Attribute {
    /// Index of the `#` token.
    at: usize,
    name: String,
    text: String,
    /// The string literal of a `#[doc = ".."]`, which is what `///` becomes.
    doc: Option<String>,
    to_test: bool,
}

/// Each top-level `#[..]` on the item, and whether the generated test needs it.
fn outer_attributes(tokens: &[TokenTree]) -> Vec<Attribute> {
    tokens
        .windows(2)
        .enumerate()
        .filter_map(|(at, pair)| match pair {
            [TokenTree::Punct(hash), TokenTree::Group(attr)]
                if hash.as_char() == '#' && attr.delimiter() == Delimiter::Bracket =>
            {
                let tokens: Vec<TokenTree> = attr.stream().into_iter().collect();
                let doc = match tokens.as_slice() {
                    [
                        TokenTree::Ident(doc),
                        TokenTree::Punct(_),
                        TokenTree::Literal(text),
                    ] if doc.to_string() == "doc" => Some(text.to_string()),
                    _ => None,
                };
                let inner: Vec<String> = tokens.iter().map(|token| token.to_string()).collect();
                let name = inner.first().cloned().unwrap_or_default();
                let kani_only = name == "cfg_attr"
                    && inner.get(1).is_some_and(|group| group.starts_with("(kani"));
                let to_test = matches!(name.as_str(), "cfg" | "ignore" | "kani") || kani_only;
                Some(Attribute {
                    at,
                    text: format!("#{attr}"),
                    to_test,
                    doc,
                    name: if kani_only { "kani".into() } else { name },
                })
            }
            _ => None,
        })
        .collect()
}

fn error(message: &str) -> TokenStream {
    format!("compile_error!({message:?});")
        .parse()
        .expect("compile_error parses")
}
