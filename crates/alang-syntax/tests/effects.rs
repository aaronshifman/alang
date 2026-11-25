#![allow(clippy::result_large_err)]

use alang_syntax::{
    AssumeDecl, EffLabel, EffRow, Sexpr, Type, assume_from, parse_expr, parse_type, read_all,
};

fn ty(src: &str) -> Type {
    parse_type(src).unwrap_or_else(|e| panic!("{src}: {e:?}"))
}

fn row(labels: &[&str], tail: Option<&str>) -> EffRow {
    EffRow {
        labels: labels
            .iter()
            .map(|s| EffLabel::Builtin(s.to_string()))
            .collect(),
        tail: tail.map(str::to_string),
    }
}

#[test]
fn brackets_read_as_their_own_sexpr_and_print_back() {
    let s = read_all("[io st | e]").unwrap();
    assert_eq!(
        s,
        vec![Sexpr::Bracket(vec![
            Sexpr::sym("io"),
            Sexpr::sym("st"),
            Sexpr::sym("|"),
            Sexpr::sym("e"),
        ])]
    );
    assert_eq!(s[0].to_string(), "[io st | e]");
    assert_eq!(read_all("[]").unwrap()[0].to_string(), "[]");
    // A bracket is a delimiter, so it ends a symbol.
    assert_eq!(read_all("a[b]").unwrap().len(), 2);
}

#[test]
fn unbalanced_brackets_are_errors() {
    assert_eq!(read_all("[io").unwrap_err().code, "parse.unexpected_eof");
    assert_eq!(read_all("io]").unwrap_err().code, "parse.unbalanced");
    assert_eq!(read_all("(a ]").unwrap_err().code, "parse.unbalanced");
    assert_eq!(read_all("[a )").unwrap_err().code, "parse.unbalanced");
}

#[test]
fn effect_rows_parse_in_arrow_results_and_print_canonically() {
    for (src, want) in [
        (
            "(-> Int (! [] Int))",
            Type::Fun(
                vec![Type::Con("Int".into(), vec![])],
                Box::new(Type::Eff(
                    row(&[], None),
                    Box::new(Type::Con("Int".into(), vec![])),
                )),
            ),
        ),
        (
            "(-> String (! [io exn] Unit))",
            Type::Fun(
                vec![Type::Con("String".into(), vec![])],
                Box::new(Type::Eff(
                    row(&["io", "exn"], None),
                    Box::new(Type::Con("Unit".into(), vec![])),
                )),
            ),
        ),
        (
            "(-> a (! [io | e] b))",
            Type::Fun(
                vec![Type::Var("a".into())],
                Box::new(Type::Eff(
                    row(&["io"], Some("e")),
                    Box::new(Type::Var("b".into())),
                )),
            ),
        ),
        (
            "(-> a (! e b))",
            Type::Fun(
                vec![Type::Var("a".into())],
                Box::new(Type::Eff(
                    row(&[], Some("e")),
                    Box::new(Type::Var("b".into())),
                )),
            ),
        ),
    ] {
        let t = ty(src);
        assert_eq!(t, want, "{src}");
        assert_eq!(t.to_sexpr().to_string(), src);
    }
}

#[test]
fn malformed_rows_are_bad_rows() {
    for src in [
        "(-> Int (! [| e] Int))",
        "(-> Int (! [io |] Int))",
        "(-> Int (! [io | e f] Int))",
        "(-> Int (! [io io] Int))",
        // `Io` is a user effect (V7); twice, or applied with a lowercase head, it is malformed.
        "(-> Int (! [Io Io] Int))",
        "(-> Int (! [Io (Io Int)] Int))",
        "(-> Int (! [(io Int)] Int))",
        "(-> Int (! [(State)] Int))",
        "(-> Int (! (io) Int))",
        "(-> Int (! [io]))",
    ] {
        assert_eq!(parse_type(src).unwrap_err().code, "parse.bad_row", "{src}");
    }
}

#[test]
fn brackets_outside_rows_are_misplaced() {
    assert_eq!(
        parse_expr("(f [x])").unwrap_err().code,
        "parse.misplaced_bracket"
    );
    // `(List [a])` is a row argument (V7); whether `List` takes a row is the checker's business.
    assert_eq!(
        parse_type("(-> [a] Int)").unwrap_err().code,
        "parse.misplaced_bracket"
    );
    assert_eq!(
        parse_type("(-> Int (! [io] [a]))").unwrap_err().code,
        "parse.misplaced_bracket"
    );
}

#[test]
fn assume_total_parses_and_prints_back() {
    let s = read_all("(assume-total geo.area)").unwrap();
    let a = assume_from(&s[0], 0).unwrap();
    assert_eq!(
        a,
        AssumeDecl {
            name: "geo.area".into()
        }
    );
    assert_eq!(a.to_sexpr().to_string(), "(assume-total geo.area)");
    for bad in ["(assume-total)", "(assume-total f g)", "(assume-total (f))"] {
        let s = read_all(bad).unwrap();
        assert_eq!(
            assume_from(&s[0], 0).unwrap_err().code,
            "parse.bad_form",
            "{bad}"
        );
    }
    let s = read_all("(assume-total Shape)").unwrap();
    assert_eq!(assume_from(&s[0], 0).unwrap_err().code, "parse.bad_name");
}

#[test]
fn assume_total_is_a_form() {
    let fs = alang_syntax::parse_forms("(assume-total f)").unwrap();
    assert_eq!(
        fs[0],
        alang_syntax::Form::AssumeTotal(AssumeDecl { name: "f".into() })
    );
    assert_eq!(fs[0].name(), "f");
    assert_eq!(fs[0].to_sexpr().to_string(), "(assume-total f)");
}
