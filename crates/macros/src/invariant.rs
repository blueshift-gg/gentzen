//! `#[gentzen::invariant(..)]` on a loop: Kani's loop invariant, which proves the loop for any
//! number of iterations instead of unrolling it. Stable Rust rejects attributes on loops, so the
//! enclosing fn's gentzen attribute rewrites them before the compiler sees them.

use syn::visit_mut::VisitMut;

/// Rewrites every `#[gentzen::invariant(cond)]` on a loop in `block` to
/// `#[cfg_attr(kani, kani::loop_invariant(cond))]`; other builds drop it.
pub(crate) fn rewrite(block: &mut syn::Block) -> syn::Result<()> {
    let mut loops = Loops(None);
    loops.visit_block_mut(block);
    loops.0.map_or(Ok(()), Err)
}

struct Loops(Option<syn::Error>);

impl VisitMut for Loops {
    fn visit_expr_mut(&mut self, expr: &mut syn::Expr) {
        syn::visit_mut::visit_expr_mut(self, expr);
        let attrs = match expr {
            syn::Expr::While(looped) => &mut looped.attrs,
            syn::Expr::ForLoop(looped) => &mut looped.attrs,
            syn::Expr::Loop(looped) => &mut looped.attrs,
            _ => return,
        };
        for attr in attrs.iter_mut().filter(|attr| is_invariant(attr)) {
            match attr.parse_args::<syn::Expr>() {
                Ok(cond) => {
                    *attr = syn::parse_quote!(#[cfg_attr(kani, kani::loop_invariant(#cond))])
                }
                Err(err) => match &mut self.0 {
                    Some(first) => first.combine(err),
                    None => self.0 = Some(err),
                },
            }
        }
    }
}

fn is_invariant(attr: &syn::Attribute) -> bool {
    let path = attr.path();
    path.segments.len() == 2
        && path.segments[0].ident == "gentzen"
        && path.segments[1].ident == "invariant"
}
