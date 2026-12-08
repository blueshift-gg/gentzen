//! `#[gentzen::laws(..)]`: one `#[gentzen::theorem]` per law it lists, in a test-only module.

use proc_macro::TokenStream;
use syn::{Meta, Token, parse::Parser, punctuated::Punctuated};

use crate::{error, gentzen_path};

const USAGE: &str = "list the laws to check, then any theorem settings: `#[gentzen::laws(eq, ord, hash, clone)]` or `#[gentzen::laws(eq, hash, by = bv_decide)]`";

/// Each law of `gentzen::laws`, how many values it takes, and its description (`{}` is the type).
const LAWS: [(&str, usize, &str); 4] = [
    (
        "eq",
        3,
        "`==` on `{}` is an equivalence and `!=` its negation",
    ),
    (
        "ord",
        3,
        "`cmp` on `{}` is a total order that `partial_cmp`, `<`, `<=`, `>`, `>=` and `==` agree with",
    ),
    ("hash", 2, "Equal `{}` values hash the same"),
    ("clone", 1, "A clone of a `{}` is `==` to the original"),
];

pub(crate) fn expand(attr: TokenStream, item: TokenStream) -> TokenStream {
    let input = syn::parse_macro_input!(item as syn::DeriveInput);
    let name = &input.ident;
    if !input.generics.params.is_empty() {
        return error("`gentzen::laws` goes only on types without generic parameters");
    }
    let metas = match Punctuated::<Meta, Token![,]>::parse_terminated.parse(attr) {
        Ok(metas) => metas,
        Err(err) => return err.to_compile_error().into(),
    };
    let (mut laws, mut settings, mut by) = (Vec::new(), Vec::new(), false);
    for meta in metas {
        let message = match meta {
            Meta::Path(path) => match LAWS.iter().find(|(law, ..)| path.is_ident(law)) {
                Some(law) if !laws.contains(&law) => {
                    laws.push(law);
                    continue;
                }
                Some(_) => syn::Error::new_spanned(path, "this law is listed twice"),
                None => syn::Error::new_spanned(
                    path,
                    "unknown law: one of `eq`, `ord`, `hash`, `clone`",
                ),
            },
            // Passed to each `#[theorem]` as written: `by = bv_decide`, `runs = 5_000`, ..
            Meta::NameValue(setting) => {
                by |= setting.path.is_ident("by");
                let (key, value) = (&setting.path, &setting.value);
                settings.push(quote::quote!(#key = #value));
                continue;
            }
            Meta::List(list) => syn::Error::new_spanned(list, USAGE),
        };
        return message.to_compile_error().into();
    }
    if laws.is_empty() {
        return error(USAGE);
    }
    if !by {
        settings.insert(0, quote::quote!(by = plausible));
    }
    let gentzen: proc_macro2::TokenStream = gentzen_path().parse().expect("a path parses");
    let theorems = laws.iter().map(|(law, arity, says)| {
        let law = quote::format_ident!("{law}");
        let args: Vec<_> = ["a", "b", "c"][..*arity]
            .iter()
            .map(|arg| quote::format_ident!("{arg}"))
            .collect();
        let doc = says.replace("{}", &name.to_string());
        quote::quote! {
            #[doc = #doc]
            #[#gentzen::theorem(#(#settings),*)]
            fn #law(#(#args: #name),*) -> bool {
                #gentzen::laws::#law(#(#args),*)
            }
        }
    });
    // shortcut: `super::*` misses a type declared inside a fn body; laws need a module-level type.
    let module = quote::format_ident!("{name}_laws");
    quote::quote! {
        #input
        #[cfg(test)]
        #[allow(non_snake_case)]
        mod #module {
            use super::*;
            #(#theorems)*
        }
    }
    .into()
}
