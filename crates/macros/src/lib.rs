//! Attribute macros for gentzen.

use proc_macro::TokenStream;

/// Marks a theorem: a `#[test]` under `cargo test` and a Kani proof under `cargo kani`.
#[proc_macro_attribute]
pub fn theorem(attr: TokenStream, item: TokenStream) -> TokenStream {
    let head = if attr.is_empty() {
        "#[test] #[cfg_attr(kani, kani::proof)]"
    } else {
        r#"compile_error!("`#[gentzen::theorem]` takes no arguments yet");"#
    };
    let mut out: TokenStream = head.parse().expect("static tokens parse");
    out.extend(item);
    out
}
