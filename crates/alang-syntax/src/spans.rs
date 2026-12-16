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
/// one-expression `do`). Its root may be the written name or that name qualified with the
/// source's own `(namespace …)` (`geo.f` for `f` under `(namespace geo)`). `None` where
/// nothing matches or `src` doesn't read.
pub fn locate_paths(src: &str, paths: &[&str]) -> Vec<Option<Located>> {
    locate_paths_for(src, None, paths)
}

/// `locate_paths` for an `update` of `target`, whose source may name it relative to its
/// namespace with no `(namespace …)`: a root may then be qualified with `target`'s.
pub fn locate_update_paths(src: &str, target: &str, paths: &[&str]) -> Vec<Option<Located>> {
    locate_paths_for(src, Some(target), paths)
}

fn locate_paths_for(src: &str, target: Option<&str>, paths: &[&str]) -> Vec<Option<Located>> {
    locate(src, paths, |forms| {
        let ns = forms.iter().find_map(|(s, _)| match s {
            Sexpr::List(xs) => match xs.as_slice() {
                [Sexpr::Symbol(k), Sexpr::Symbol(n)] if k == "namespace" => Some(n.clone()),
                _ => None,
            },
            _ => None,
        });
        let rec = crate::convert::recording(|| {
            for (i, (s, _)) in forms.iter().enumerate() {
                let _ = crate::convert::form_from(s, i);
            }
        })
        .1;
        let ns = ns.or_else(|| target.map(|t| crate::namespace_of(t).to_string()));
        Some((rec, ns.unwrap_or_default()))
    })
}

/// `locate_paths` for `src`, one expression converted at `root` (a `patch` source). A path's
/// root may also be `root`'s name written short, relative to its namespace.
pub fn locate_paths_in_expr(src: &str, root: &str, paths: &[&str]) -> Vec<Option<Located>> {
    locate(src, paths, |forms| {
        let [(s, _)] = forms else { return None };
        let rec = crate::convert::recording(|| {
            let _ = crate::convert::expr_from(s, &crate::AstPath::root(root));
        })
        .1;
        let name = root.split('/').next().unwrap_or(root);
        Some((rec, crate::namespace_of(name).to_string()))
    })
}

type Recorded = Vec<(String, *const Sexpr)>;

/// `paths` located in `src`, read with spans, by what `record` records converting it (and the
/// namespace a root may be qualified with).
fn locate(
    src: &str,
    paths: &[&str],
    record: impl FnOnce(&[(Sexpr, SpanNode)]) -> Option<(Recorded, String)>,
) -> Vec<Option<Located>> {
    let Some((forms, (rec, ns))) = read_spanned(src)
        .ok()
        .and_then(|forms| record(&forms).map(|r| (forms, r)))
    else {
        return vec![None; paths.len()];
    };
    resolve(&forms, &rec, &ns, paths)
}

/// Each path's node: the last one recorded at it that is in the text (desugaring may record
/// nodes it builds, which have no span).
fn resolve(
    forms: &[(Sexpr, SpanNode)],
    rec: &[(String, *const Sexpr)],
    ns: &str,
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
                .filter(|(r, _)| same_path(p, r, ns))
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
        && !n.synthetic
    {
        debug_assert_eq!(xs.len(), n.kids.len(), "a span per list item");
        for (x, k) in xs.iter().zip(&n.kids) {
            index(x, k, at);
        }
    }
}

fn symbols_in(s: &Sexpr, n: &SpanNode, out: &mut Vec<(String, usize, usize)>) {
    match s {
        Sexpr::Symbol(t) => out.push((t.clone(), n.start, n.end)),
        Sexpr::List(xs) | Sexpr::Bracket(xs) if !n.synthetic => {
            for (x, k) in xs.iter().zip(&n.kids) {
                symbols_in(x, k, out);
            }
        }
        _ => {}
    }
}

/// `p` (a diagnostic's path) and `r` (a recorded one) name the same node: equal, or equal
/// once a root written relative to `ns` is qualified with it.
fn same_path(p: &str, r: &str, ns: &str) -> bool {
    let qualified = |long: &str, short: &str| {
        !ns.is_empty()
            && long
                .strip_prefix(ns)
                .and_then(|l| l.strip_prefix('.'))
                .is_some_and(|l| l == short)
    };
    p == r || qualified(p, r) || qualified(r, p)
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
    fn only_the_sources_own_namespace_qualifies_a_root() {
        let src = "(namespace geo)\n(def f (g 1))";
        let got = locate_paths(
            src,
            &["other.f/body/head", "geox.f/body/head", "f/body/head"],
        );
        assert!(got[0].is_none() && got[1].is_none(), "{got:?}");
        assert_eq!(text(src, &got[2]), "g");
        // With no namespace, a dependent's qualified path is another name's.
        let got = locate_paths("(def f (g 1))", &["other.f/body/head"]);
        assert!(got[0].is_none(), "{got:?}");
        // A patch's root is the full name; a short diagnostic root is relative to its namespace.
        let got =
            locate_paths_in_expr("(g 1)", "geo.f/body", &["f/body/head", "other.f/body/head"]);
        assert!(got[0].is_some() && got[1].is_none(), "{got:?}");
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
    fn three_holes_are_not_mistaken_for_a_lists_items() {
        // `(string-append a (string-append " " …))` has three items, as many as the holes:
        // a match by length alone would pair `a`'s node with the span of `b`.
        let src = "(def f #f\"{a} {b} {c}\")";
        let got = locate_paths(src, &["f/body", "f/body/arg[0]", "f/body/arg[1]"]);
        assert_eq!(text(src, &got[0]), "#f\"{a} {b} {c}\"");
        assert!(got[1].is_none() && got[2].is_none(), "{got:?}");
        assert!(got[0].as_ref().unwrap().symbols.is_empty());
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
