//! Source positions for node paths (W1b fixes): which bytes of a submitted source a
//! diagnostic's `path` names, and the symbol tokens inside them.

use std::collections::HashMap;

use crate::reader::{SpanNode, read_spanned};
use crate::sexpr::Sexpr;

/// The bytes a path names in a source, and every symbol token in them (text, start, end).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Located {
    pub start: usize,
    pub end: usize,
    pub symbols: Vec<(String, usize, usize)>,
}

/// Each of `paths` located in `src`, a source of top-level forms as `define` takes it.
/// A path matches the node converted at it, the innermost one when several share it (a
/// one-expression `do`). Its root may be the written name or a qualified one (`geo.f`
/// for `f` under `(namespace geo)`). `None` where nothing matches or `src` doesn't read.
pub fn locate_paths(src: &str, paths: &[&str]) -> Vec<Option<Located>> {
    let Ok(forms) = read_spanned(src) else {
        return vec![None; paths.len()];
    };
    let (_, rec) = crate::convert::recording(|| {
        for (i, (s, _)) in forms.iter().enumerate() {
            let _ = crate::convert::form_from(s, i);
        }
    });
    resolve(&forms, &rec, paths)
}

/// `locate_paths` for `src`, one expression converted at `root` (a `patch` source).
pub fn locate_paths_in_expr(src: &str, root: &str, paths: &[&str]) -> Vec<Option<Located>> {
    let Ok(forms) = read_spanned(src) else {
        return vec![None; paths.len()];
    };
    let [(s, _)] = forms.as_slice() else {
        return vec![None; paths.len()];
    };
    let (_, rec) = crate::convert::recording(|| {
        let _ = crate::convert::expr_from(s, &crate::AstPath::root(root));
    });
    resolve(&forms, &rec, paths)
}

/// Each path's node: the last one recorded at it that is in the text (desugaring may record
/// nodes it builds, which have no span).
fn resolve(
    forms: &[(Sexpr, SpanNode)],
    rec: &[(String, *const Sexpr)],
    paths: &[&str],
) -> Vec<Option<Located>> {
    let mut at: HashMap<*const Sexpr, (&Sexpr, &SpanNode)> = HashMap::new();
    for (s, n) in forms {
        index(s, n, &mut at);
    }
    paths
        .iter()
        .map(|p| {
            let (s, n) = rec
                .iter()
                .rev()
                .filter(|(r, _)| same_path(p, r))
                .find_map(|(_, ptr)| at.get(ptr))?;
            let mut symbols = Vec::new();
            symbols_in(s, n, &mut symbols);
            Some(Located {
                start: n.start,
                end: n.end,
                symbols,
            })
        })
        .collect()
}

fn index<'a>(
    s: &'a Sexpr,
    n: &'a SpanNode,
    at: &mut HashMap<*const Sexpr, (&'a Sexpr, &'a SpanNode)>,
) {
    at.insert(s as *const Sexpr, (s, n));
    if let Sexpr::List(xs) | Sexpr::Bracket(xs) = s
        && xs.len() == n.kids.len()
    {
        for (x, k) in xs.iter().zip(&n.kids) {
            index(x, k, at);
        }
    }
}

fn symbols_in(s: &Sexpr, n: &SpanNode, out: &mut Vec<(String, usize, usize)>) {
    match s {
        Sexpr::Symbol(t) => out.push((t.clone(), n.start, n.end)),
        Sexpr::List(xs) | Sexpr::Bracket(xs) if xs.len() == n.kids.len() => {
            for (x, k) in xs.iter().zip(&n.kids) {
                symbols_in(x, k, out);
            }
        }
        _ => {}
    }
}

/// `p` and `r` name the same node: equal, or one is the other with its root qualified.
fn same_path(p: &str, r: &str) -> bool {
    let q = |long: &str, short: &str| {
        long.len() > short.len()
            && long.ends_with(short)
            && long.as_bytes()[long.len() - short.len() - 1] == b'.'
    };
    p == r || q(p, r) || q(r, p)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text<'a>(src: &'a str, l: &Option<Located>) -> &'a str {
        let l = l.as_ref().unwrap();
        &src[l.start..l.end]
    }

    #[test]
    fn locates_a_path_and_its_symbols() {
        let src = "; c\n(def f (fn (y) (cond ((< y 0) (frobnicat y)) (else y))))";
        let got = locate_paths(
            src,
            &["f/body/fn-body/then", "f/body/fn-body/else", "g/body"],
        );
        assert_eq!(text(src, &got[0]), "(frobnicat y)");
        let then = got[0].as_ref().unwrap();
        let syms: Vec<_> = then.symbols.iter().map(|(s, _, _)| s.as_str()).collect();
        assert_eq!(syms, ["frobnicat", "y"]);
        let (_, a, b) = &then.symbols[0];
        assert_eq!(&src[*a..*b], "frobnicat");
        assert_eq!(text(src, &got[1]), "y");
        assert!(got[2].is_none());
    }

    #[test]
    fn a_qualified_diagnostic_root_matches_the_written_one() {
        let src = "(namespace geo)\n(def f (g 1))";
        let got = locate_paths(src, &["geo.f/body/head"]);
        assert_eq!(text(src, &got[0]), "g");
    }

    #[test]
    fn an_expression_source_is_located_under_its_root() {
        let got = locate_paths_in_expr(
            "(+ x (frobnicat 1))",
            "f/body/fn-body",
            &["f/body/fn-body/arg[1]/head"],
        );
        let l = got[0].as_ref().unwrap();
        assert_eq!((l.start, l.end), (6, 15));
    }

    #[test]
    fn patterns_and_types_are_located() {
        let src = "(def g : (-> Shape Int) (fn (s) (match s ((Sqaure w) w))))";
        let got = locate_paths(
            src,
            &[
                "g/body/fn-body/arm[0]/pat",
                "g/type/arg[0]",
                "g/body/fn-body/arm[0]/rhs",
            ],
        );
        assert_eq!(text(src, &got[0]), "(Sqaure w)");
        assert_eq!(text(src, &got[1]), "Shape");
        assert_eq!(text(src, &got[2]), "w");
    }

    #[test]
    fn interpolated_strings_degrade_to_their_own_span() {
        let src = "(def f #f\"a {(g 1)} b\")";
        let got = locate_paths(src, &["f/body", "f/body/arg[0]"]);
        assert_eq!(text(src, &got[0]), "#f\"a {(g 1)} b\"");
        assert!(got[1].is_none());
    }

    #[test]
    fn an_unreadable_source_locates_nothing() {
        assert_eq!(locate_paths("(def f (g 1)", &["f/body"]), vec![None]);
        assert_eq!(
            locate_paths_in_expr("1 2", "f/body", &["f/body"]),
            vec![None]
        );
    }
}
