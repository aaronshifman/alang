#![allow(clippy::result_large_err)]

use alang_interp::{
    Budget, CapturedIo, Config, Decoded, Expansions, Inputs, Obj, Outcome, Phase, Word,
    prepare_with_data, run_applied,
};
use alang_store::Codebase;
use alang_syntax::parse_expr;
use alang_types::check_expr;

fn program(cb: &Codebase, expr: &str, extra: &[alang_store::Hash]) -> alang_lower::Program {
    let cx = cb.eval_context().unwrap();
    let checked = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    let def = cx.convert(&checked).unwrap();
    let config = Config::default();
    prepare_with_data(
        cb,
        &cx,
        &def,
        extra,
        &[],
        Phase::Eval,
        &config,
        &mut Budget::new(&config),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap()
}

#[test]
fn applies_curried_arguments() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(def add (fn (x y) (+ x y)))").unwrap();
    let prog = program(&cb, "add", &[]);
    let config = Config::default();
    let (r, _) = run_applied(
        &prog,
        &mut CapturedIo::default(),
        &config,
        &mut Budget::new(&config),
        &|_| Ok(vec![Word::int(2), Word::int(3)]),
    );
    let Ok(Outcome::Value(w)) = r else {
        panic!("{r:?}")
    };
    assert_eq!(w.decode(), Decoded::Int(5));
}

#[test]
fn extra_data_types_are_in_the_constructor_table() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(data (List a) (Nil) (Cons a (List a)))\n(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))").unwrap();
    let list = cb.view("List").unwrap().item.hash;
    // Only the prelude's constructors, which every program has.
    let bare = program(&cb, "(fn (xs) 0)", &[]);
    assert!(!bare.ctors.iter().any(|c| c.name == "Cons"));
    let prog = program(&cb, "len", &[list]);
    let id = |n: &str| prog.ctors.iter().position(|c| c.name == n).unwrap() as u32;
    let (cons, nil) = (id("Cons"), id("Nil"));
    let config = Config {
        check_leaks: true,
        ..Config::default()
    };
    let (r, heap) = run_applied(
        &prog,
        &mut CapturedIo::default(),
        &config,
        &mut Budget::new(&config),
        &|i: &mut Inputs| {
            let h = i.heap();
            let tail = h.alloc(Obj::Ctor {
                tag: cons,
                fields: vec![Word::int(2), Word::ctor(nil)],
            });
            Ok(vec![h.alloc(Obj::Ctor {
                tag: cons,
                fields: vec![Word::int(1), tail],
            })])
        },
    );
    let Ok(Outcome::Value(w)) = r else {
        panic!("{r:?}")
    };
    assert_eq!(w.decode(), Decoded::Int(2));
    assert_eq!(heap.live(), 0);
}

#[test]
fn extra_group_not_mentioned_by_entry_is_inserted() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(data (List a) (Nil) (Cons a (List a)))")
        .unwrap();
    let list = cb.view("List").unwrap().item.hash;
    // Only the prelude's constructors, which every program has.
    let bare = program(&cb, "(fn (xs) 0)", &[]);
    assert!(!bare.ctors.iter().any(|c| c.name == "Cons"));
    let prog = program(&cb, "(fn (xs) 0)", &[list]);
    let id = |n: &str| prog.ctors.iter().position(|c| c.name == n).unwrap() as u32;
    let (cons, nil) = (id("Cons"), id("Nil"));
    let config = Config {
        check_leaks: true,
        ..Config::default()
    };
    let (r, heap) = run_applied(
        &prog,
        &mut CapturedIo::default(),
        &config,
        &mut Budget::new(&config),
        &|i: &mut Inputs| {
            let h = i.heap();
            Ok(vec![h.alloc(Obj::Ctor {
                tag: cons,
                fields: vec![Word::int(1), Word::ctor(nil)],
            })])
        },
    );
    let Ok(Outcome::Value(w)) = r else {
        panic!("{r:?}")
    };
    assert_eq!(w.decode(), Decoded::Int(0));
    assert_eq!(heap.live(), 0);
}

#[test]
fn a_fault_in_an_applied_call_unwinds_and_releases_everything() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(def greeting (string-append \"hi\" \"!\"))\n(def shout (fn (x) (let ((g greeting) (s (string-append x g))) (panic s))))").unwrap();
    let prog = program(&cb, "shout", &[]);
    let config = Config {
        check_leaks: true,
        ..Config::default()
    };
    let (r, heap) = run_applied(
        &prog,
        &mut CapturedIo::default(),
        &config,
        &mut Budget::new(&config),
        &|i: &mut Inputs| Ok(vec![i.heap().alloc(Obj::Str("hey".into()))]),
    );
    let f = r.unwrap_err();
    assert_eq!((f.code, f.message.as_str()), ("eval.panic", "heyhi!"));
    assert!(f.unwound);
    // The frames and the globals were released.
    assert_eq!(heap.live(), 0);
}

#[test]
fn arguments_not_yet_applied_are_released_after_a_fault() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def f (fn (x) (let ((u (string-length (panic x)))) (fn (y) (string-append x y)))))",
    )
    .unwrap();
    let prog = program(&cb, "f", &[]);
    let config = Config {
        check_leaks: true,
        ..Config::default()
    };
    let (r, heap) = run_applied(
        &prog,
        &mut CapturedIo::default(),
        &config,
        &mut Budget::new(&config),
        &|i: &mut Inputs| {
            let h = i.heap();
            Ok(vec![
                h.alloc(Obj::Str("a".into())),
                h.alloc(Obj::Str("b".into())),
            ])
        },
    );
    let f = r.unwrap_err();
    assert_eq!(f.code, "eval.panic");
    assert!(f.unwound);
    assert_eq!(heap.live(), 0);
}

#[test]
fn a_canonical_function_the_entry_does_not_name_is_kept_through_expansion() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def wr-items (let ((f (fn (w) (match w ((Wr n) n))))) f))
         (data Wr (canonical-via wr-items) (Wr Int))",
    )
    .unwrap();
    // Pruning after expansion keeps `wr-items`, which only the type names.
    let prog = program(&cb, "(eq (Wr 1) (Wr 1))", &[]);
    let wr = prog.ctors.iter().position(|c| c.name == "Wr").unwrap();
    let k = prog.ctor_canon[wr].unwrap() as usize;
    assert_eq!(prog.funs[prog.canon[k].fun as usize].name, "canon%Wr");
}

/// An argument builder calls an applied function (a generate-via function, L1): it runs to its
/// end in the entry task, and its owned result is the argument.
#[test]
fn a_builder_calls_applied_functions() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define("(def twice (fn (n) (Two n n)))\n(data T (generate-via twice) (Two Int Int))")
        .unwrap();
    let cx = cb.eval_context().unwrap();
    let twice = cx.resolver().term("twice").unwrap();
    let checked = check_expr(
        cx.env(),
        &parse_expr("(fn (t) (match t ((Two a b) (+ a b))))").unwrap(),
    )
    .unwrap();
    let def = cx.convert(&checked).unwrap();
    let config = Config {
        check_leaks: true,
        ..Config::default()
    };
    let prog = prepare_with_data(
        &cb,
        &cx,
        &def,
        &[],
        &[twice],
        Phase::Eval,
        &config,
        &mut Budget::new(&config),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap();
    let fun = prog.applied[&twice];
    let (r, heap) = run_applied(
        &prog,
        &mut CapturedIo::default(),
        &config,
        &mut Budget::new(&config),
        &|i: &mut Inputs| Ok(vec![i.apply(fun, Word::int(3))?]),
    );
    let Ok(Outcome::Value(w)) = r else {
        panic!("{r:?}")
    };
    assert_eq!(w.decode(), Decoded::Int(6));
    assert_eq!(heap.live(), 0);
}

/// A fault inside an applied call ends the run with everything released: the entry's value,
/// the globals and the call's own frames.
#[test]
fn a_builder_fault_releases_everything() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def deep (fn (n) (if (< n 1) 0 (+ 1 (deep (- n 1))))))
(assume-total deep)
(def label (string-append \"a\" \"b\"))
(def mk (fn (n) (W (+ (string-length label) (deep n)))))
(data W (generate-via mk) (W Int))",
    )
    .unwrap();
    let cx = cb.eval_context().unwrap();
    let mk = cx.resolver().term("mk").unwrap();
    let entry = "(let ((s (string-append \"x\" \"y\"))) (fn (w) (match w ((W n) (+ n (string-length s))))))";
    let checked = check_expr(cx.env(), &parse_expr(entry).unwrap()).unwrap();
    let def = cx.convert(&checked).unwrap();
    let config = Config {
        check_leaks: true,
        max_depth: 40,
        ..Config::default()
    };
    let prog = prepare_with_data(
        &cb,
        &cx,
        &def,
        &[],
        &[mk],
        Phase::Eval,
        &config,
        &mut Budget::new(&config),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap();
    let fun = prog.applied[&mk];
    let run = |n: i64| {
        run_applied(
            &prog,
            &mut CapturedIo::default(),
            &config,
            &mut Budget::new(&config),
            &|i: &mut Inputs| Ok(vec![i.apply(fun, Word::int(n))?]),
        )
    };
    // Shallow: the global is read, and the value comes back.
    let (r, heap) = run(3);
    let Ok(Outcome::Value(w)) = r else {
        panic!("{r:?}")
    };
    assert_eq!(w.decode(), Decoded::Int(7));
    assert_eq!(heap.live(), 0);
    // Deep: the stack overflows inside `mk`.
    let (r, heap) = run(1000);
    let f = r.unwrap_err();
    assert_eq!(f.code, "eval.stack_overflow", "{f:?}");
    assert!(f.unwound, "{f:?}");
    assert_eq!(heap.live(), 0);
}
