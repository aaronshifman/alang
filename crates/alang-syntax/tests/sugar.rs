// Test helpers return `Diagnostic` by value, same as the library (see the allow in src/lib.rs).
#![allow(clippy::result_large_err)]

use alang_syntax::*;

fn ex(src: &str) -> Result<Expr, Diagnostic> {
    expr_from(&read_all(src).unwrap()[0], &AstPath::root("e"))
}

fn err(src: &str) -> (String, Option<String>) {
    let d = ex(src).unwrap_err();
    (d.code, d.path)
}

fn v(n: &str) -> Expr {
    Expr::Var(n.into())
}

fn int(n: i64) -> Expr {
    Expr::Lit(Lit::Int(n))
}

#[test]
fn the_new_words_are_reserved_everywhere_a_name_is_bound() {
    for w in ["do", "cond", "else", "->>"] {
        assert!(KEYWORDS.contains(&w), "{w}");
        for src in [
            format!("(def {w} 1)"),
            format!("(def f (fn ({w}) 1))"),
            format!("(def f (let (({w} 1)) 2))"),
            format!("(def f (fn (x) (match x ({w} 1))))"),
            format!("(law {w} (fn (x) true))"),
        ] {
            let ds = parse_forms(&src).unwrap_err();
            assert_eq!(ds[0].code, "parse.reserved_word", "{src}: {ds:?}");
        }
        // Not a value either.
        assert_eq!(err(&format!("(f {w})")).0, "parse.reserved_word", "{w}");
    }
}

#[test]
fn do_is_one_let_with_discarding_binders() {
    assert_eq!(ex("(do x)").unwrap(), v("x"));
    assert_eq!(
        ex("(do (p 1) (p 2) 3)").unwrap(),
        Expr::Let(
            vec![
                ("_".into(), Expr::App(Box::new(v("p")), vec![int(1)])),
                ("_".into(), Expr::App(Box::new(v("p")), vec![int(2)])),
            ],
            Box::new(int(3)),
        )
    );
    // The same node as the let it stands for: same core, same hash.
    assert_eq!(
        ex("(do a b c)").unwrap(),
        ex("(let ((_ a) (_ b)) c)").unwrap()
    );
}

#[test]
fn do_errors_have_the_expansions_paths() {
    let (code, path) = err("(do)");
    assert_eq!(
        (code.as_str(), path.as_deref()),
        ("parse.bad_form", Some("e"))
    );
    assert!(
        ex("(do)")
            .unwrap_err()
            .hint
            .unwrap()
            .contains("at least one")
    );
    assert_eq!(
        err("(do 1 Nil 2)"),
        ("parse.bare_constructor".into(), Some("e/bind[1]".into()))
    );
    assert_eq!(
        err("(do 1 2 Nil)"),
        ("parse.bare_constructor".into(), Some("e/let-body".into()))
    );
    assert_eq!(
        err("(do Nil)"),
        ("parse.bare_constructor".into(), Some("e".into()))
    );
}

#[test]
fn do_counts_depth_like_its_let() {
    // A `do` of n expressions nests n-1 levels, as `let` with n-1 bindings does.
    let deep = format!("(do {} 1)", "0 ".repeat(MAX_DEPTH + 1));
    assert_eq!(err(&deep).0, "parse.too_deep");
    let edge = format!("(do {} 1)", "0 ".repeat(MAX_DEPTH));
    assert!(ex(&edge).is_ok());
}
