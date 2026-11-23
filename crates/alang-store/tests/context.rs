#![allow(clippy::result_large_err)]

use alang_store::*;
use alang_syntax::parse_expr;
use alang_types::check_expr;

const LEN: &str = "(data (L a) (N) (C a (L a)))\n\
                   (def len (fn (xs) (match xs ((N) 0) ((C _ t) (+ 1 (len t))))))";

#[test]
fn groups_load_by_hash() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(LEN).unwrap();
    let len = c.view("len").unwrap().item;
    let g = c.term_group(&len.hash).unwrap();
    assert!(matches!(g[len.idx as usize].body, HCore::Lam { .. }));
    let l = c.view("L").unwrap().item;
    assert_eq!(
        c.data_group(&l.hash).unwrap()[l.idx as usize].ctors.len(),
        2
    );
    assert_eq!(c.data_group(&len.hash).unwrap_err().code, "internal");
    assert_eq!(c.term_name(&len.hash, len.idx).unwrap(), "len");
    c.update("len", "(def len (fn (xs) 0))").unwrap();
    assert!(c.term_name(&len.hash, len.idx).unwrap().starts_with("len#"));
}

#[test]
fn expressions_convert_against_one_view() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(LEN).unwrap();
    let len = c.view("len").unwrap().item;
    let cx = c.eval_context().unwrap();
    let d = check_expr(cx.env(), &parse_expr("(len (C 1 (N)))").unwrap()).unwrap();
    let h = cx.convert(&d).unwrap();
    let HCore::App(f, _) = &h.body else {
        panic!("{:?}", h.body)
    };
    assert!(matches!(
        &**f,
        HCore::Ref { target: TermRef::Def { group, index }, .. }
            if *group == len.hash && *index == len.idx
    ));
    assert_eq!(cx.resolver().term("len"), Some((len.hash, len.idx)));
}
