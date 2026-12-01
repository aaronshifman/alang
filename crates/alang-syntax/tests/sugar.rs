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

#[allow(dead_code)] // used by later Y1 tasks
fn v(n: &str) -> Expr {
    Expr::Var(n.into())
}

#[allow(dead_code)] // used by later Y1 tasks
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
