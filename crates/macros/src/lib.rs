//! Attribute macros for gentzen.

use proc_macro::{Delimiter, Spacing, TokenStream, TokenTree};
use proc_macro_crate::{FoundCrate, crate_name};

/// Marks a theorem. `cargo gentzen` runs every theorem and nothing else.
///
/// ```ignore
/// #[gentzen::theorem]                                // checks itself: `check(..).run()`
/// fn vault_invariants() { .. }
///
/// #[gentzen::theorem(by = bv_decide)]                // arguments are ∀ variables
/// fn conserves(a: u64, b: u64) -> bool { .. }
///
/// #[gentzen::theorem(by = plausible, runs = 5_000)]  // options: `plausible().runs(5_000)`
/// fn monotonic(a: u64, b: u64) -> bool { .. }
/// ```
///
/// - `by = bv_decide` also makes the theorem a Kani proof.
/// - The report describes it with `description = ".."`, else the doc comment's first paragraph.
/// - The fn stays as written; a generated test calls it.
#[proc_macro_attribute]
pub fn theorem(attr: TokenStream, item: TokenStream) -> TokenStream {
    let Settings {
        tactic,
        options,
        description,
    } = match settings(attr) {
        Ok(settings) => settings,
        Err(message) => return error(message),
    };
    let tokens: Vec<TokenTree> = item.into_iter().collect();
    let found = tokens.windows(3).find_map(|window| match window {
        [
            TokenTree::Ident(kw),
            TokenTree::Ident(name),
            TokenTree::Group(params),
        ] if kw.to_string() == "fn" && params.delimiter() == Delimiter::Parenthesis => {
            Some((name.to_string(), !params.stream().is_empty()))
        }
        _ => None,
    });
    let Some((name, has_args)) = found else {
        return error("`#[gentzen::theorem]` goes on a non-generic `fn`");
    };
    let attrs = outer_attributes(&tokens);
    if attrs.iter().any(|attr| attr.name == "should_panic") {
        return error("a theorem must hold; test expected failures with a plain `#[test]`");
    }
    let gentzen = match crate_name("gentzen") {
        Ok(FoundCrate::Name(renamed)) => format!("::{renamed}"),
        Ok(FoundCrate::Itself) => "crate".to_owned(),
        Err(_) => "::gentzen".to_owned(),
    };
    let (kani, returns, run) = match (has_args, tactic) {
        (false, None) => ("", "-> impl ::std::process::Termination", name.clone()),
        (true, Some(tactic)) => {
            // gentzen's own tactics need no import; options are builder calls.
            let path = if matches!(tactic.as_str(), "bv_decide" | "plausible") {
                format!("{gentzen}::")
            } else {
                String::new()
            };
            let by = format!("{path}{tactic}(){options}");
            let kani = if tactic == "bv_decide" {
                "#[cfg_attr(kani, kani::proof)]"
            } else {
                ""
            };
            (kani, "", format!("|| {gentzen}::forall({name}).by({by})"))
        }
        (false, _) => {
            return error(
                "`by = ..` proves a claim over arguments; add the ∀ variables as fn arguments",
            );
        }
        (true, None) => {
            return error(
                "a theorem with arguments needs a tactic: `#[gentzen::theorem(by = ..)]`",
            );
        }
    };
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
    // `cargo gentzen` runs only tests with this prefix; it must match `THEOREM_MARKER` there.
    let test = format!(
        "#[test] {gate} {kani} {for_test} #[allow(non_snake_case)]
        fn __gentzen_theorem_{marked}() {returns} {{
            {gentzen}::run_theorem(env!(\"CARGO_PKG_NAME\"), concat!(module_path!(), \"::{marked}\"), {doc}, {run})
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

struct Settings {
    tactic: Option<String>,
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
    if settings.tactic.is_none() && !settings.options.is_empty() {
        return Err("tactic options need a tactic: `by = plausible, runs = 5_000`");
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
