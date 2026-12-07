//! `#[derive(Arbitrary)]`: bolero and Kani generators, field by field.

use proc_macro::TokenStream;

use crate::{error, gentzen_path};

pub(crate) fn expand(item: TokenStream) -> TokenStream {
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
