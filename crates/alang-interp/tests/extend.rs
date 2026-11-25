#![allow(clippy::result_large_err)]

use alang_interp::*;
use alang_store::{Codebase, EvalContext, HDef};
use alang_syntax::parse_expr;
use alang_types::check_expr;

/// `both` is a splice reached by the base program and by the extension; `only` is reached only
/// by the extension. Each prints its name when its splice runs.
const DEFS: &str = "(data T (A) (B Int))\n\
    (def both : Int (splice (let ((u (println \"both\"))) (quote 10))))\n\
    (def only : Int (splice (let ((u (println \"only\"))) (quote 100))))\n\
    (def f (fn (x) (B (+ x both))))\n\
    (def k (+ both 1))\n\
    (def g (fn (x) (match (f x) ((A) 0) ((B n) (+ n only)))))";

fn convert(cx: &EvalContext, expr: &str) -> HDef {
    let checked = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    cx.convert(&checked).unwrap()
}

#[test]
fn an_extension_runs_and_agrees_with_a_fresh_lowering() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(DEFS).unwrap_or_else(|d| panic!("{d:#?}"));
    let cx = cb.eval_context().unwrap();
    let config = Config {
        check_leaks: true,
        ..Config::default()
    };
    let mut cache = Expansions::default();

    let mut io = CapturedIo::default();
    let base = prepare(
        &cb,
        &cx,
        &convert(&cx, "(f 2)"),
        Phase::Eval,
        &config,
        &mut Budget::new(&config),
        &mut io,
        &mut cache,
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(io.stdout.matches("both").count(), 1, "{:?}", io.stdout);
    assert_eq!(io.stdout.matches("only").count(), 0, "{:?}", io.stdout);

    let mut io = CapturedIo::default();
    let ext = prepare_extension(
        &cb,
        &cx,
        &base,
        &convert(&cx, "(+ (g 3) k)"),
        &config,
        &mut Budget::new(&config),
        &mut io,
        &mut cache,
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    // The shared splice is not run again; the new one runs once.
    assert_eq!(io.stdout.matches("both").count(), 0, "{:?}", io.stdout);
    assert_eq!(io.stdout.matches("only").count(), 1, "{:?}", io.stdout);
    assert_eq!(&ext.funs[..base.funs.len()], &base.funs[..]);
    assert_eq!(&ext.globals[..base.globals.len()], &base.globals[..]);
    assert_eq!(&ext.ctors[..base.ctors.len()], &base.ctors[..]);
    for (k, l) in &base.members {
        assert_eq!(ext.members.get(k), Some(l));
    }

    let mut io = CapturedIo::default();
    let (r, mut heap) = run(&ext, &mut io, &config, &mut Budget::new(&config));
    let Ok(Outcome::Value(w)) = r else {
        panic!("{r:?}")
    };
    let shown = structural::show(&heap, &ext, w, &mut Budget::new(&config)).unwrap();
    heap.dec(w).unwrap();
    assert_eq!(heap.live(), 0);

    let fresh = eval(&cb, "(+ (g 3) k)", &config).unwrap();
    assert_eq!(fresh.outcome, EvalOutcome::Value(shown.clone()));
    assert_eq!(shown, "124");
}

#[test]
fn an_extension_can_quote_a_base_member() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(def f (fn (x) (+ x 1)))\n(def q (quote (f 1)))")
        .unwrap_or_else(|d| panic!("{d:#?}"));
    let cx = cb.eval_context().unwrap();
    let config = Config::default();
    let mut cache = Expansions::default();
    let mut budget = Budget::new(&config);
    let mut io = CapturedIo::default();
    let base = prepare(
        &cb,
        &cx,
        &convert(&cx, "q"),
        Phase::Eval,
        &config,
        &mut budget,
        &mut io,
        &mut cache,
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    let ext = prepare_extension(
        &cb,
        &cx,
        &base,
        &convert(&cx, "(quote (f 2))"),
        &config,
        &mut budget,
        &mut io,
        &mut cache,
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(&ext.code_refs[..], &base.code_refs[..]);
    let (r, _) = run(&ext, &mut io, &config, &mut budget);
    assert!(matches!(r, Ok(Outcome::Value(_))), "{r:?}");
}
