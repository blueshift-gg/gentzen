//! `#[theorem]`: the attribute settings, `#[range]` arguments, and the generated test.

use proc_macro::{Delimiter, Spacing, TokenStream, TokenTree};

use crate::{error, gentzen_path};

pub(crate) fn expand(attr: TokenStream, item: TokenStream) -> TokenStream {
    let Settings {
        tactic,
        uses,
        unwind,
        options,
        description,
    } = match settings(attr) {
        Ok(settings) => settings,
        Err(message) => return error(message),
    };
    let exhaust = tactic.as_deref().map(|t| t.trim_start_matches("r#")) == Some("exhaust");
    let (item, inputs, helper) = match ranges(item, exhaust) {
        Ok(ranged) => ranged,
        Err(err) => return err.to_compile_error().into(),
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
    let path = if matches!(
        named,
        "decide" | "bv_decide" | "plausible" | "induction" | "fuzz"
    ) {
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
        (false, "fuzz") => {
            return error(
                "`fuzz` searches a claim's arguments: add the ∀ variables as fn arguments",
            );
        }
        (false, "induction") if !returns => {
            return error(
                "an induction theorem returns its `Inductive`: `fn t() -> Inductive<S, A> { inductive(init, step).theorem(..) }`",
            );
        }
        (false, "decide" | "plausible" | "exhaust") if !returns => {
            return error(
                "a spec theorem returns its spec: `fn t() -> Spec<S> { spec(..).action(..).theorem(..) }`, without `.run()`",
            );
        }
        // Neither arguments nor a spec: a body that runs threads, e.g. `by = interleave`.
        (false, _) if !returns => format!("|| {gentzen}::threads({name}).by({by})"),
        // `Inductive::by` checks it in full; there is no `.run()`.
        (false, "induction") => format!("|| {name}().by({by})"),
        (_, "exhaust") if !options.is_empty() => {
            return error("`exhaust` takes no options: it checks every input of the ranges");
        }
        (false, "exhaust") => {
            return error(
                "`exhaust` checks every input: add the arguments, each with `#[gentzen::range(..)]`",
            );
        }
        // `inputs` is `.exhaust(..)` here: the enumeration replaces the tactic.
        (true, "exhaust") => format!("|| {gentzen}::forall({name}){inputs}"),
        (true, _) => format!("|| {gentzen}::forall({name}){inputs}.by({by})"),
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
    if unwind.is_some() && !proves {
        return error("`unwind` bounds the loops of a Kani proof: `by = bv_decide` or `induction`");
    }
    let unwind = unwind.map_or_else(String::new, |n| {
        format!("#[cfg_attr(kani, kani::unwind({n}))]")
    });
    // Kani replaces each call with the contract, which `cargo gentzen` names in the trust base.
    let stubs: String = uses
        .iter()
        .map(|function| format!("#[cfg_attr(kani, kani::stub_verified({function}))]"))
        .collect();
    let kani = if proves {
        format!("#[cfg_attr(kani, kani::proof)] {unwind} {stubs}")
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
    if !helper.is_empty() {
        out.extend(gate.parse::<TokenStream>().expect("gate parses"));
        out.extend(helper);
    }
    out
}

/// Strips `#[gentzen::range(..)]` off arguments: each becomes an `assume` at the top of the body
/// (what Kani sees) and a bounded generator (what sampling draws from), or for `exhaust` the
/// product of every range. Both live in a helper fn built from tokens, keeping spans and hygiene.
fn ranges(item: TokenStream, exhaust: bool) -> syn::Result<(TokenStream, String, TokenStream)> {
    use syn::ext::IdentExt;
    let Ok(mut function) = syn::parse::<syn::ItemFn>(item.clone()) else {
        return Ok((item, String::new(), TokenStream::new()));
    };
    crate::invariant::rewrite(&mut function.block)?;
    let gentzen: proc_macro2::TokenStream = gentzen_path().parse().expect("a path parses");
    let (mut assumes, mut generators, mut types, mut ranges) =
        (Vec::<syn::Stmt>::new(), Vec::new(), Vec::new(), Vec::new());
    let mut conditional = None;
    for input in &mut function.sig.inputs {
        let syn::FnArg::Typed(typed) = input else {
            continue;
        };
        if typed.attrs.iter().any(|attr| attr.path().is_ident("cfg")) {
            conditional = Some(typed.clone());
        }
        let ty = &typed.ty;
        types.push(ty.clone());
        let at = typed.attrs.iter().position(is_range);
        let Some(at) = at else {
            if exhaust {
                return Err(syn::Error::new_spanned(
                    typed,
                    "`by = exhaust` needs `#[gentzen::range(..)]` on every argument",
                ));
            }
            generators.push(quote::quote!(#gentzen::__private::produce::<#ty>()));
            continue;
        };
        let range: syn::Expr = typed.attrs.remove(at).parse_args()?;
        let syn::Pat::Ident(name) = &*typed.pat else {
            return Err(syn::Error::new_spanned(
                typed,
                "`#[gentzen::range(..)]` needs a plain argument name",
            ));
        };
        let name = &name.ident;
        assumes.push(syn::parse_quote!(#gentzen::assume((#range).contains(&#name));));
        generators.push(quote::quote!(#range));
        ranges.push(range);
    }
    if assumes.is_empty() {
        return Ok((
            quote::quote!(#function).into(),
            String::new(),
            TokenStream::new(),
        ));
    }
    if let Some(typed) = conditional {
        return Err(syn::Error::new_spanned(
            typed,
            "`#[gentzen::range(..)]` theorems cannot have `#[cfg]` arguments",
        ));
    }
    function.block.stmts.splice(0..0, assumes);
    let helper = quote::format_ident!("__gentzen_inputs_{}", function.sig.ident.unraw());
    if exhaust {
        // Nested loops, innermost last: `r0.flat_map(|v0| r1.map(|v1| (v0, v1)))`. Range items are
        // `Copy`.
        let vars: Vec<_> = (0..ranges.len())
            .map(|i| quote::format_ident!("__gentzen_{i}"))
            .collect();
        let mut each = quote::quote!((#(#vars,)*));
        for (at, (range, var)) in ranges.iter().zip(&vars).enumerate().rev() {
            let step = if at + 1 == ranges.len() {
                quote::quote!(map)
            } else {
                quote::quote!(flat_map)
            };
            each = quote::quote!((#range).into_iter().#step(move |#var| #each));
        }
        let helper_fn = quote::quote! {
            #[cfg(test)]
            #[allow(non_snake_case)]
            fn #helper() -> impl ::core::iter::Iterator<Item = (#(#types,)*)> {
                #each
            }
        };
        let call = format!(".exhaust({helper}())");
        return Ok((quote::quote!(#function).into(), call, helper_fn.into()));
    }
    // Ranges may not use other arguments: each generator is drawn on its own.
    let helper_fn = quote::quote! {
        #[cfg(test)]
        #[allow(non_snake_case)]
        fn #helper() -> impl #gentzen::Inputs<(#(#types,)*)> {
            (#(#generators,)*)
        }
    };
    let call = format!(".inputs({helper}())");
    Ok((quote::quote!(#function).into(), call, helper_fn.into()))
}

/// `#[gentzen::range(..)]`, under whatever name the consumer gave the crate.
fn is_range(attr: &syn::Attribute) -> bool {
    let segments: Vec<String> = attr
        .path()
        .segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect();
    let gentzen = gentzen_path();
    let krate = gentzen.trim_start_matches("::");
    segments.len() == 2 && segments[0] == krate && segments[1] == "range"
}

struct Settings {
    tactic: Option<String>,
    /// Functions whose proved contract a Kani proof uses instead of their body.
    uses: Vec<String>,
    /// Kani's loop bound: an integer literal.
    unwind: Option<u32>,
    /// `.key(value)` builder calls on the tactic.
    options: String,
    /// A string literal.
    description: Option<String>,
}

/// `key = value, ..`: `by` names the tactic, `description` is a string, `uses` and `unwind` go to
/// Kani, and any other key is an option.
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
        unwind: None,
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
            ("unwind", _) if settings.unwind.is_some() => return Err("`unwind` is given twice"),
            ("unwind", value) => {
                let bound = match value {
                    [TokenTree::Literal(n)] => unwind_bound(n),
                    _ => None,
                };
                settings.unwind =
                    Some(bound.ok_or("`unwind` takes an integer, e.g. `unwind = 50`")?);
            }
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

/// `50`, `1_000`, `0x32` or `50u32` as a number, as Kani reads `kani::unwind`.
fn unwind_bound(literal: &proc_macro::Literal) -> Option<u32> {
    syn::parse_str::<syn::LitInt>(&literal.to_string())
        .ok()?
        .base10_parse()
        .ok()
}
