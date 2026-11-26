//! The names of a property's inputs, from its stored source.

use alang_store::{Codebase, PropInfo};
use alang_syntax::{Expr, Form};

/// The names of `p`'s `n` inputs, from its stored source (a law's `fn`, or a spec row's
/// `prop`'s `fn`, whose parameters are only the inputs: the subject is not one of them).
pub(crate) fn param_names(cb: &Codebase, p: &PropInfo, n: usize) -> Vec<String> {
    let named = cb
        .stored_source(p.kind, &p.name)
        .ok()
        .flatten()
        .and_then(|src| source_params(&src))
        .unwrap_or_default();
    with_fallback(&named, n)
}

/// `n` input names from `named`, with `input N` (1-based) for one missing or written `_`.
fn with_fallback(named: &[String], n: usize) -> Vec<String> {
    (0..n)
        .map(|i| match named.get(i) {
            Some(x) if x != "_" => x.clone(),
            _ => format!("input {}", i + 1),
        })
        .collect()
}

/// The parameters of the property function in one stored form, if it is a `fn`.
fn source_params(src: &str) -> Option<Vec<String>> {
    let forms = alang_syntax::parse_forms(src).ok()?;
    let mut e = match forms.first()? {
        Form::Law(l) => &l.body,
        Form::Spec(s) => &s.props.first()?.body,
        _ => return None,
    };
    while let Expr::The(_, inner) = e {
        e = inner;
    }
    match e {
        Expr::Fn(params, _) => Some(params.clone()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn input_names_come_from_the_fn_with_fallbacks() {
        let ps = source_params("(law l (fn (a _ c) true))").unwrap();
        assert_eq!(ps, ["a", "_", "c"]);
        assert_eq!(with_fallback(&ps, 3), ["a", "input 2", "c"]);
        let ps = source_params("(spec f : (-> Int Int) (prop p (fn (x) (eq (f x) x))))").unwrap();
        assert_eq!(ps, ["x"]);
        // An example has no `fn`, so no names (and no inputs to name).
        assert_eq!(source_params("(law ex true)"), None);
        assert!(with_fallback(&[], 0).is_empty());
        // Unparseable or too short: `input N`.
        assert_eq!(source_params("(law"), None);
        assert_eq!(with_fallback(&[], 2), ["input 1", "input 2"]);
    }
}
