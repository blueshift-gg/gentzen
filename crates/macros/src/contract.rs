//! `#[contract]`: Kani `requires`/`ensures` plus a theorem that checks them.

use crate::gentzen_path;

pub(crate) fn expand(
    attr: proc_macro2::TokenStream,
    item: proc_macro2::TokenStream,
) -> syn::Result<proc_macro2::TokenStream> {
    use syn::parse::Parser;
    let fail = |at: &dyn quote::ToTokens, message: &str| Err(syn::Error::new_spanned(at, message));
    let clauses =
        syn::punctuated::Punctuated::<syn::Meta, syn::Token![,]>::parse_terminated.parse2(attr)?;
    let mut function: syn::ItemFn = syn::parse2(item)?;
    crate::invariant::rewrite(&mut function.block)?;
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
