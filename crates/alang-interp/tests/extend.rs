#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_store::{Codebase, EvalContext, HDef};
use alang_syntax::parse_expr;
use alang_types::check_expr;

/// `both` is a splice reached by the base program and by the extension; `only` is reached only
/// by the extension. Splices can't print, so whether one runs shows in the steps it costs: each
/// spins for about 100 000 steps (the counts differ so that they are two members).
const DEFS: &str = "(data T (A) (B Int))\n\
    (def spin (fn (n) (if (eq n 0) 0 (spin (- n 1)))))\n\
    (def both : Int (splice (let ((u (spin 10000))) (quote 10))))\n\
    (def only : Int (splice (let ((u (spin 10001))) (quote 100))))\n\
    (def f (fn (x) (B (+ x both))))\n\
    (def k (+ both 1))\n\
    (def g (fn (x) (match (f x) ((A) 0) ((B n) (+ n only)))))";

/// Room for one of `DEFS`'s splices to run, but not two.
const ONE_SPLICE: u64 = 150_000;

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
    // A budget with room for one splice run: preparing under it shows that at most one ran.
    let one = Config {
        max_steps: ONE_SPLICE,
        timeout: Duration::from_secs(60),
        ..config.clone()
    };
    let ds = eval(&cb, "(+ both only)", &one).unwrap_err();
    assert_eq!(ds[0].code, "eval.budget_exceeded", "{ds:#?}");
    let mut cache = Expansions::default();

    let mut io = CapturedIo::default();
    let base = prepare(
        &cb,
        &cx,
        &convert(&cx, "(f 2)"),
        Phase::Eval,
        &one,
        &mut Budget::new(&one),
        &mut io,
        &mut cache,
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));

    // The shared splice is not run again; the new one runs once.
    let ext = prepare_extension(
        &cb,
        &cx,
        &base,
        &convert(&cx, "(+ (g 3) k)"),
        &one,
        &mut Budget::new(&one),
        &mut io,
        &mut cache,
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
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

/// `ev` and `od` are one mutually recursive group: the base calls only `ev`, the extension only
/// `od`. `twice` and `twice-add` (whose body has a lambda) are reached only by the extension.
const MORE: &str = "(def add (fn (x y) (+ x y)))\n\
    (def ev (fn (n) (if (<= n 0) 1 (od (- n 1)))))\n\
    (def od (fn (n) (if (<= n 0) 0 (ev (- n 1)))))\n\
    (def twice (fn (h x) (h (h x))))\n\
    (def twice-add (fn (k x) (twice (fn (y) (+ y k)) x)))";

#[test]
fn an_extension_partially_applies_base_functions_and_builds_closures() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(MORE).unwrap_or_else(|d| panic!("{d:#?}"));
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
        &convert(&cx, "(+ (add 1 2) (ev 4))"),
        Phase::Eval,
        &config,
        &mut Budget::new(&config),
        &mut io,
        &mut cache,
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    let src = "(let ((n 10) (p (add 1)) (q (fn (y) (+ y n)))) \
               (+ (p 2) (+ (twice q 1) (+ (twice-add 5 1) (od 3)))))";
    let ext = prepare_extension(
        &cb,
        &cx,
        &base,
        &convert(&cx, src),
        &config,
        &mut Budget::new(&config),
        &mut io,
        &mut cache,
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(&ext.funs[..base.funs.len()], &base.funs[..]);
    for (k, l) in &base.members {
        assert_eq!(ext.members.get(k), Some(l));
    }
    // The whole group was lowered with the base: `od` is not lowered again.
    let named = |p: &alang_lower::Program, n: &str| p.funs.iter().filter(|f| f.name == n).count();
    assert_eq!(named(&base, "od"), 1);
    assert_eq!(named(&ext, "od"), 1);
    // The wrapper for `(add 1)` is new, and it tail-calls the base's `add`.
    let add = ext.funs.iter().position(|f| f.name == "add").unwrap();
    assert!(add < base.funs.len());
    let w = ext
        .funs
        .iter()
        .position(|f| f.name == "add/curry1")
        .unwrap();
    assert!(w >= base.funs.len());
    assert!(
        ext.funs[w].blocks.iter().any(
            |b| matches!(b.term, alang_lower::Term::TailCall { fun, .. } if fun as usize == add)
        )
    );
    assert_eq!(
        ext.funs[ext.entry as usize].name,
        alang_lower::EXTENSION_ENTRY
    );
    assert!(
        ext.funs[base.funs.len()..]
            .iter()
            .any(|f| f.name.starts_with("twice-add/fn"))
    );

    let (r, mut heap) = run(&ext, &mut io, &config, &mut Budget::new(&config));
    let Ok(Outcome::Value(w)) = r else {
        panic!("{r:?}")
    };
    let shown = structural::show(&heap, &ext, w, &mut Budget::new(&config)).unwrap();
    heap.dec(w).unwrap();
    assert_eq!(heap.live(), 0);
    let fresh = eval(&cb, src, &config).unwrap();
    assert_eq!(fresh.outcome, EvalOutcome::Value(shown.clone()));
    assert_eq!(shown, "36");
}
