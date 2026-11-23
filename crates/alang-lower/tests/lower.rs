#![allow(clippy::result_large_err)]

use alang_lower::*;
use alang_store::{Codebase, HDef};
use alang_syntax::parse_expr;
use alang_types::check_expr;

/// A codebase holding `defs`, and `expr` checked and converted against it.
pub fn setup(defs: &str, expr: &str) -> (Codebase, HDef) {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap();
    }
    let cx = c.eval_context().unwrap();
    let d = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    let h = cx.convert(&d).unwrap();
    (c, h)
}

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
                    (def len (fn (xs) (match xs ((Nil) 0) ((Cons _ t) (+ 1 (len t))))))\n\
                    (def two (+ 1 1))\n\
                    (def unused 5)";

#[test]
fn collects_what_the_entry_reaches() {
    let (c, h) = setup(LIST, "(+ two (len (Cons 1 (Nil))))");
    let col = collect(&c, &h).unwrap();
    let names: Vec<&str> = col.terms.values().map(|m| m.name.as_str()).collect();
    assert!(
        names.contains(&"len") && names.contains(&"two"),
        "{names:?}"
    );
    assert!(!names.contains(&"unused"));
    assert_eq!(col.data.len(), 1);
    let ctors = Ctors::new(&col.data);
    let names: Vec<(&str, u32)> = ctors
        .infos
        .iter()
        .map(|i| (i.name.as_str(), i.arity))
        .collect();
    assert_eq!(names, [("Nil", 0), ("Cons", 2)]);
}
