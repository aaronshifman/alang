//! `debug_eval`: pure expressions evaluated in a paused frame (debugger spec §3, A13–A15).
#![allow(clippy::result_large_err)]

mod common;

use std::time::Duration;

use alang_interp::debug::*;
use alang_interp::*;
use alang_store::{Codebase, Probe, ProbeAt};
use alang_types::{Labels, Opacity, Shape};
use common::*;

#[test]
fn eval_reads_locals_and_calls_definitions() {
    let (cb, mut s, _, e) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (let ((y (+ x 1))) (+ 0 (g y)))))",
        "(+ 0 (f 5))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(+ n 1)").unwrap(), "7");
    assert_eq!(eval_at(&cb, &e, &mut s, 1, "(g (+ x y))").unwrap(), "22");
    // The entry's frame has no locals, but its definitions are in scope.
    assert_eq!(eval_at(&cb, &e, &mut s, 2, "(f 1)").unwrap(), "4");
    // The session continues as if nothing happened.
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 12"]);
}

#[test]
fn eval_sees_closures_and_refs_by_reference() {
    let (cb, mut s, _, e) = session_cb(
        "(def ap (fn (h r) (h (ref-get r))))\n(def f (fn (k) (let ((r (ref 41))) (ap (fn (v) (+ v k)) r))))",
        "(f 1)",
    );
    s.set_breaks(vec![brk(&cb, 1, "ap")]).unwrap();
    s.step(Mode::Continue).unwrap();
    assert_eq!(
        eval_at(&cb, &e, &mut s, 0, "(h (ref-get r))").unwrap(),
        "42"
    );
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 42"]);
}

#[test]
fn effects_are_refused() {
    // (A polymorphic `n` would refuse `ref-set!` at its type; this one is a `(Ref Int)`.)
    let (cb, mut s, _, e) = session_cb("(def g (fn (n) (+ 0 (ref-get n))))", "(g (ref 1))");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap(); // in g: n is a Ref made before the eval
    // io and async are refused statically, from the expression's row (A16).
    for (x, label) in [
        ("(println \"x\")", "`io`"),
        ("(random-seed)", "`io`"),
        ("(now-ms)", "`async`"),
    ] {
        let r = eval_at(&cb, &e, &mut s, 0, x);
        assert!(
            matches!(&r, Err(DebugError::Diagnostics(ds))
                if ds[0].code == "debug.eval_effect" && ds[0].message.contains(label)),
            "{x}: {r:?}"
        );
    }
    // st is allowed statically; writing to a Ref made before the eval is refused as it runs.
    let r = eval_at(&cb, &e, &mut s, 0, "(ref-set! 2 n)");
    assert!(matches!(r, Err(DebugError::Effect(_))), "{r:?}");
    // Storing the old Ref into a new one writes only new state (the container is the last
    // argument, S1).
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(let ((b (ref n)) (u (ref-set! n b))) (ref-get (ref-get b)))"
        )
        .unwrap(),
        "1"
    );
    // Local state is allowed.
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(let ((r (ref 1)) (u (ref-set! 5 r))) (ref-get r))"
        )
        .unwrap(),
        "5"
    );
    // The refused write did not happen, and the session still runs.
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 1"]);
}

#[test]
fn type_errors_and_missing_locals_are_reported() {
    let (cb, mut s, _, e) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(string-length n)") else {
        panic!()
    };
    assert_eq!(ds[0].code, "type.mismatch", "{ds:?}");
    assert!(ds[0].hint.is_none(), "{ds:?}");
    assert_eq!(ds[0].path.as_deref(), Some("expr/arg[0]"), "{ds:?}");
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "zzz") else {
        panic!()
    };
    assert_eq!(ds[0].code, "resolve.unknown_var", "{ds:?}");
    assert_eq!(ds[0].path.as_deref(), Some("expr"), "{ds:?}");
}

/// The bug report (repro/debug-eval-polymorphic): in `id`, `x : a` holds 3, so `a` is `Int`
/// here (D1.5).
#[test]
fn a_polymorphic_local_is_typed_at_its_value() {
    for def in [
        "(def id : (forall (a) (-> a a)) (fn (x) x))",
        "(def id (fn (x) x))",
    ] {
        let (cb, mut s, _, e) = session_cb(def, "(id 3)");
        s.set_breaks(vec![brk(&cb, 1, "id")]).unwrap();
        s.step(Mode::Continue).unwrap();
        assert_eq!(
            eval_at(&cb, &e, &mut s, 0, "(+ x 1)").unwrap(),
            "4",
            "{def}"
        );
    }
}

#[test]
fn nested_data_refines_its_arguments() {
    let (cb, mut s, _, e) = session_cb(
        "(data (List a) (Nil) (Cons a (List a)))\n(def hd (fn (xs d) (match xs ((Cons y _) y) ((Nil) d))))",
        "(hd (Cons (Pair 1 \"s\") (Nil)) (Pair 0 \"\"))",
    );
    s.set_breaks(vec![brk(&cb, 1, "hd")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let probe = probe_at(&cb, &mut s, "xs");
    assert_eq!(probe.type_text, "(List (Pair Int String))");
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(match d ((Pair n t) (+ n (string-length t))))"
        )
        .unwrap(),
        "0"
    );
}

#[test]
fn an_empty_list_and_a_function_stay_rigid() {
    let (cb, mut s, _, e) = session_cb(
        "(data (List a) (Nil) (Cons a (List a)))\n(def ap (fn (f xs) (match xs ((Nil) 0) ((Cons y _) (f y)))))",
        "(ap (fn (k) k) (Nil))",
    );
    s.set_breaks(vec![brk(&cb, 1, "ap")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let probe = probe_at(&cb, &mut s, "xs");
    assert_eq!(probe.type_text, "(List a)");
    assert!(probe.instance.is_empty(), "{:?}", probe.instance);
    // A function's value shows nothing of its type, so `f` stays at the rigid variable.
    assert_eq!(probe_at(&cb, &mut s, "f").type_text, "(-> a Int)");
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(f 1)") else {
        panic!()
    };
    assert_eq!(ds[0].code, "type.mismatch", "{ds:?}");
}

#[test]
fn locals_that_share_a_variable_refine_it_together() {
    let (cb, mut s, _, e) = session_cb(
        "(data (List a) (Nil) (Cons a (List a)))\n(def push (fn (xs y) (Cons y xs)))",
        "(push (Nil) 3)",
    );
    s.set_breaks(vec![brk(&cb, 1, "push")]).unwrap();
    s.step(Mode::Continue).unwrap();
    // `xs` (Nil) says nothing; `y` (3) says `a` is Int, so `xs` is a `(List Int)` too.
    assert_eq!(probe_at(&cb, &mut s, "xs").type_text, "(List Int)");
    assert_eq!(
        eval_at(&cb, &e, &mut s, 0, "(Cons (+ y 1) xs)").unwrap(),
        "(Cons 4 (Nil))"
    );
}

#[test]
fn an_opaque_type_refines_to_itself() {
    let (cb, mut s, _, e) = session_cb(
        "(data (Box a) (opaque) (MkBox a))\n(def id (fn (x) x))",
        "(id (MkBox 3))",
    );
    s.set_breaks(vec![brk(&cb, 1, "id")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let probe = probe_at(&cb, &mut s, "x");
    assert_eq!(probe.type_text, "(Box Int)");
    assert_eq!(
        probe.instance,
        vec![("a".to_string(), "(Box Int)".to_string())]
    );
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "(MkBox 3)");
}

#[test]
fn effects_are_still_refused_at_the_instance() {
    let (cb, mut s, _, e) = session_cb("(def id (fn (x) x))", "(id 3)");
    s.set_breaks(vec![brk(&cb, 1, "id")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(println (show (+ x 1)))")
    else {
        panic!()
    };
    assert_eq!(ds[0].code, "debug.eval_effect", "{ds:?}");
}

/// `debug_probe_held` of `expr` in the paused task's innermost frame, which is in a member.
fn probe_at(cb: &Codebase, s: &mut Session, expr: &str) -> Probe {
    probe_in(cb, s, 0, expr).unwrap()
}

/// `debug_probe_held` of `expr` in frame `frame` of the paused task, which is in a member.
fn probe_in(
    cb: &Codebase,
    s: &mut Session,
    frame: usize,
    expr: &str,
) -> Result<Probe, Vec<alang_syntax::Diagnostic>> {
    let site = s.frame_site(None, frame).unwrap();
    let cx = cb.eval_context().unwrap();
    let held = cx.name_shapes(s.frame_shapes(site).unwrap());
    let (h, i) = site.member.unwrap();
    cb.debug_probe_held(&cx, ProbeAt::Member(h, i), site.node, expr, &held)
}

/// The defs of a frame where refining `a` to Int clashes with the definition: EXPR binding
/// `r`'s element type to Int conflicts with the later `(C x …)` at the rigid `a`.
const ACC: &str = "(data (L a) (N) (C a (L a)))\n(def kk2 (fn (z) (Pair z 0)))\n(def acc (fn (x) (let ((r (ref (N)))) (let ((u (kk2 r))) (let ((v (ref-set! (C x (N)) r))) (ref-get r))))))";

#[test]
fn an_expression_the_instance_breaks_is_typed_for_every_instance() {
    let (cb, mut s, _, e) = session_cb(ACC, "(acc 3)");
    s.set_breaks(vec![brk(&cb, 1, "kk2")]).unwrap();
    s.step(Mode::Continue).unwrap();
    // At the instance, EXPR would fix `r`'s element type to Int, which the definition's own
    // `(ref-set! (C x (N)) r)` (at the rigid `a`) then clashes with: typed for every instance.
    let p = probe_in(&cb, &mut s, 1, "(C x (ref-get r))").unwrap();
    assert_eq!(p.type_text, "(L a)");
    assert!(p.instance.is_empty(), "{:?}", p.instance);
    let notes: Vec<_> = p.notes.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(notes, ["debug.every_instance"]);
    assert_eq!(
        eval_at(&cb, &e, &mut s, 1, "(C x (ref-get r))").unwrap(),
        "(C 3 (N))"
    );
}

#[test]
fn a_probe_s_type_is_at_the_instance() {
    let (cb, mut s, _, _) = session_cb(ACC, "(acc 3)");
    s.set_breaks(vec![brk(&cb, 1, "kk2")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let p = probe_in(&cb, &mut s, 1, "(ref-get r)").unwrap();
    assert_eq!(p.instance, vec![("a".to_string(), "Int".to_string())]);
    assert_eq!(p.type_text, "(L Int)");
    assert!(p.notes.is_empty(), "{:?}", p.notes);
}

#[test]
fn a_closure_frame_is_refined_through_its_captures() {
    let (cb, mut s, _, e) = session_cb(
        "(def k (fn (v) v))\n(def mk (fn (x) (fn (u) (Pair (k 0) (Pair x u)))))",
        "((mk 3) \"s\")",
    );
    s.set_breaks(vec![brk(&cb, 1, "k")]).unwrap();
    s.step(Mode::Continue).unwrap();
    // Frame 1 is the closure `mk` returned: `x` is its capture, `u` its parameter.
    let p = probe_in(&cb, &mut s, 1, "(Pair x u)").unwrap();
    assert_eq!(p.type_text, "(Pair Int String)", "{:?}", p.instance);
    assert_eq!(
        eval_at(&cb, &e, &mut s, 1, "(+ x (string-length u))").unwrap(),
        "4"
    );
}

#[test]
fn a_task_frame_is_refined_from_its_values() {
    let (cb, mut s, _, e) = session_cb(
        "(def id (fn (x) x))\n(def go (fn (u) (scope (fn (sc) (await (spawn (fn () (id 3)) sc))))))",
        "(go 0)",
    );
    s.set_breaks(vec![brk(&cb, 1, "id")]).unwrap();
    s.step(Mode::Continue).unwrap();
    assert_eq!(probe_at(&cb, &mut s, "x").type_text, "Int");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(+ x 1)").unwrap(), "4");
}

#[test]
fn a_let_polymorphic_local_is_skipped() {
    let (cb, mut s, _, e) = session_cb(
        "(def g (fn (n) n))\n(def f (fn (x) (let ((k (fn (y) y))) (Pair (g (k x)) (Pair (k 1) x)))))",
        "(f 3)",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    // `k` is generalised, so its value isn't read; `x` still refines `a`.
    assert_eq!(probe_in(&cb, &mut s, 1, "(k x)").unwrap().type_text, "Int");
    assert_eq!(eval_at(&cb, &e, &mut s, 1, "(k \"s\")").unwrap(), "\"s\"");
}

#[test]
fn a_moved_local_is_unavailable() {
    // `s` is consumed by the call to g (its last use), so f's frame no longer owns it.
    let (cb, mut sess, _, e) = session_cb(
        "(def g (fn (t) (string-length t)))\n(def f (fn (s) (+ 0 (g s))))",
        "(+ 0 (f \"abc\"))",
    );
    sess.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    sess.step(Mode::Continue).unwrap();
    let r = eval_at(&cb, &e, &mut sess, 1, "(string-length s)");
    assert!(
        matches!(&r, Err(DebugError::Unavailable(m)) if m.contains("`s`")),
        "{r:?}"
    );
    // An expression that does not name it still runs there.
    assert_eq!(eval_at(&cb, &e, &mut sess, 1, "(g \"xy\")").unwrap(), "2");
    assert_eq!(steps(&mut sess, &[Mode::Continue]), ["value 3"]);
}

#[test]
fn a_bad_frame_is_reported() {
    let (cb, mut s, _, e) = session_cb("(def g (fn (n) n))", "(g 1)");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let r = eval_at(&cb, &e, &mut s, 9, "1");
    assert!(matches!(r, Err(DebugError::BadFrame(_))), "{r:?}");
}

#[test]
fn a_probe_reports_its_type() {
    let (cb, mut s, _, _) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let cx = cb.eval_context().unwrap();
    let (h, i) = site.member.unwrap();
    let p = cb
        .debug_probe(&cx, ProbeAt::Member(h, i), site.node, "(fn (k) (+ n k))")
        .unwrap();
    assert_eq!(p.type_text, "(-> Int Int)");
    let names: Vec<(&str, bool)> = p.scope.iter().map(|(_, n, u)| (n.as_str(), *u)).collect();
    assert_eq!(names, [("n", true)]);
    let p = cb
        .debug_probe(&cx, ProbeAt::Member(h, i), site.node, "2")
        .unwrap();
    assert!(!p.scope[0].2);
    // A monomorphic frame has no type variables for its values to show.
    let p = probe_at(&cb, &mut s, "n");
    assert_eq!(p.type_text, "Int");
    assert!(p.instance.is_empty(), "{:?}", p.instance);
}

#[test]
fn a_fault_in_the_expression_is_reported_and_the_session_goes_on() {
    let (cb, mut s, _, e) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(/ n 0)") else {
        panic!()
    };
    assert!(ds[0].code.starts_with("eval."), "{ds:?}");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "n").unwrap(), "1");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);
}

#[test]
fn a_final_fault_can_still_be_evaluated_at() {
    let (cb, mut s, _, e) = session_cb("(def d (fn (x) (/ 10 x)))", "(+ 0 (d 0))");
    let r = s.step(Mode::Continue).unwrap();
    assert!(matches!(r.stop, Stop::Fault { last: true, .. }), "{r:?}");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(+ x 1)").unwrap(), "1");
}

#[test]
fn a_spec_property_s_frame_sees_its_wrapper_s_binders() {
    let cb = codebase(
        "(spec inc : (-> Int Int) (prop up (fn (n) (< n (inc n)))))\n(def inc (fn (x) (+ x 1)))",
    );
    let cx = cb.eval_context().unwrap();
    let p = cb.props().unwrap().into_iter().next().unwrap();
    let at = || ProbeAt::Member(p.member.hash, p.member.idx);
    // Node 8 is `(inc n)` (see the source map's tests).
    let probe = cb.debug_probe(&cx, at(), 8, "(+ n 1)").unwrap();
    assert_eq!(probe.type_text, "Int");
    let used: Vec<(&str, bool)> = probe
        .scope
        .iter()
        .map(|(_, n, u)| (n.as_str(), *u))
        .collect();
    assert_eq!(used, [("inc", false), ("inc", false), ("n", true)]);
    // The local `inc` (the implementation under test) shadows the definition.
    let probe = cb.debug_probe(&cx, at(), 8, "(inc n)").unwrap();
    let used: Vec<bool> = probe.scope.iter().map(|(_, _, u)| *u).collect();
    assert_eq!(used, [false, true, true]);
}

#[test]
fn objects_the_paused_program_freed_do_not_make_new_state_look_old() {
    // The strings are freed before g runs, so the heap has free slots below the watermark.
    let (cb, mut s, _, e) = session_cb(
        "(def g (fn (n) (+ n 0)))",
        "(g (string-length (string-append (show 12345) (show 678))))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(let ((r (ref 1)) (u (ref-set! 5 r))) (ref-get r))"
        )
        .unwrap(),
        "5"
    );
    // The set-aside slots are reusable again once the eval is done.
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 8"]);
}

#[test]
fn an_unconstrained_type_prints_as_unit() {
    let (cb, mut s, _, _) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let (h, i) = site.member.unwrap();
    let cx = cb.eval_context().unwrap();
    let p = cb
        .debug_probe(&cx, ProbeAt::Member(h, i), site.node, "(fn (z) z)")
        .unwrap();
    assert_eq!(p.type_text, "(-> Unit Unit)");
}

#[test]
fn an_expression_that_conflicts_with_a_local_s_later_use_is_its_own_error() {
    // Paused in `b`, inside `h`'s frame: `v` is only known to be an Int by the `+` after it,
    // so the probe's error is outside EXPR, but the unchanged definition checks.
    let (cb, mut s, _, e) = session_cb(
        "(def b (fn () true))\n(def f (fn (k) (let ((h (fn (v) (if (b) v (+ v k))))) (h 1))))",
        "(f 2)",
    );
    s.set_breaks(vec![brk(&cb, 1, "b")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 1, "(string-length v)") else {
        panic!()
    };
    assert_eq!(ds[0].code, "type.mismatch", "{ds:?}");
    assert_eq!(ds[0].path.as_deref(), Some("expr"), "{ds:?}");
    let hint = ds[0].hint.as_deref().unwrap_or("");
    assert!(hint.contains("conflicts"), "{ds:?}");
    assert!(!hint.contains("no longer type-checks"), "{ds:?}");
    assert_eq!(eval_at(&cb, &e, &mut s, 1, "(+ v k)").unwrap(), "3");
}

#[test]
fn a_monomorphic_definition_s_parameters_keep_their_types() {
    let (cb, mut s, _, e) = session_cb(
        "(def b (fn () true))\n(def f (fn (x) (if (b) x (+ x 1))))",
        "(f 1)",
    );
    s.set_breaks(vec![brk(&cb, 1, "b")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 1, "(string-length x)") else {
        panic!()
    };
    assert_eq!(ds[0].code, "type.mismatch", "{ds:?}");
    assert!(
        ds[0].path.as_deref().unwrap_or("").starts_with("expr"),
        "{ds:?}"
    );
    assert!(
        !ds[0]
            .hint
            .as_deref()
            .unwrap_or("")
            .contains("no longer type-checks"),
        "{ds:?}"
    );
}

#[test]
fn a_site_the_session_has_moved_on_from_is_refused() {
    let (cb, mut s, _, e) = session_cb(
        "(def h (fn (t) (string-length t)))\n(def g (fn (n) (+ n (h \"ab\"))))",
        "(g 1)",
    );
    s.set_breaks(vec![brk(&cb, 1, "g"), brk(&cb, 2, "h")])
        .unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let cx = cb.eval_context().unwrap();
    let (mh, mi) = site.member.unwrap();
    let probe = cb
        .debug_probe(&cx, ProbeAt::Member(mh, mi), site.node, "(+ n 1)")
        .unwrap();
    let cfg = Config::default();
    let ext = prepare_extension(
        &cb,
        &cx,
        s.program(),
        &probe.def,
        &cfg,
        &mut Budget::new(&cfg),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap();
    s.step(Mode::Continue).unwrap(); // into h: frame 0 is now h's
    let r = s.eval(site, ext, probe.scope, Halt::new());
    assert!(
        matches!(&r, Err(DebugError::BadFrame(m)) if m.contains("changed")),
        "{r:?}"
    );
    assert_eq!(eval_at(&cb, &e, &mut s, 1, "(+ n 1)").unwrap(), "2");
}

#[test]
fn a_program_that_is_not_an_extension_is_refused() {
    let (cb, mut s, _, _) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let cx = cb.eval_context().unwrap();
    let (_, _, _, (_, other)) = session_cb("(def k (fn (x) x))", "(k 7)");
    let cfg = Config::default();
    let ext = prepare(
        &cb,
        &cx,
        &other,
        Phase::Eval,
        &cfg,
        &mut Budget::new(&cfg),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    );
    // `other` names `k`, which `cb` lacks: build a program unrelated to the session instead.
    let ext = ext.unwrap_or_else(|_| {
        let d = cx
            .convert(
                &alang_types::check_expr(cx.env(), &alang_syntax::parse_expr("(+ 1 2)").unwrap())
                    .unwrap(),
            )
            .unwrap();
        prepare(
            &cb,
            &cx,
            &d,
            Phase::Eval,
            &cfg,
            &mut Budget::new(&cfg),
            &mut CapturedIo::default(),
            &mut Expansions::default(),
        )
        .unwrap()
    });
    let r = s.eval(site, ext, Vec::new(), Halt::new());
    assert!(
        matches!(&r, Err(DebugError::Diagnostics(ds)) if ds[0].code == "internal"),
        "{r:?}"
    );
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);
}

#[test]
fn an_eval_out_of_steps_leaves_the_session_running() {
    let config = Config {
        max_steps: 200_000,
        ..long()
    };
    let (cb, mut s, _, e) = session_in(
        codebase("(def spin (fn (n) (spin n)))\n(def g (fn (n) (* n 2)))"),
        "(g 1)",
        with_config(config),
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(spin 1)") else {
        panic!()
    };
    assert!(ds[0].code.starts_with("eval."), "{ds:?}");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "n").unwrap(), "1");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);
}

#[test]
fn an_eval_after_the_run_ran_out_of_steps_has_its_own() {
    let config = Config {
        max_steps: 5_000,
        ..long()
    };
    let (cb, mut s, _, e) = session_opts(
        "(def spin (fn (n) (spin (+ n 1))))",
        "(spin 0)",
        with_config(config),
    );
    let r = s.step(Mode::Continue).unwrap();
    assert!(
        matches!(&r.stop, Stop::Fault { code, last: true, .. } if code == "eval.budget_exceeded"),
        "{r:?}"
    );
    let v = eval_at(&cb, &e, &mut s, 0, "(+ n 1)").unwrap();
    assert!(v.parse::<u64>().is_ok(), "{v}");
}

#[test]
fn an_eval_after_a_long_pause_still_has_the_run_s_time() {
    // An eval's sub-run has the session's limits afresh, however long the session paused.
    // `(count 20000 0)` runs well past one deadline check (every 4096 steps).
    let config = Config {
        timeout: Duration::from_secs(1),
        ..Config::default()
    };
    let (cb, mut s, _, e) = session_opts(
        "(def count (fn (n acc) (if (< n 1) acc (count (- n 1) (+ acc 1)))))\n(def g (fn (n) (* n 2)))",
        "(g 1)",
        with_config(config),
    );
    std::thread::sleep(Duration::from_millis(1500));
    assert_eq!(
        eval_at(&cb, &e, &mut s, 0, "(count 20000 0)").unwrap(),
        "20000"
    );
}

#[test]
fn a_fault_in_a_definition_the_expression_calls_says_where() {
    // `d` is reached by the session's program, so it has a map; `d2` is not, and is named.
    let (cb, mut s, _, e) = session_cb(
        "(def d (fn (x) (/ 10 x)))\n(def d2 (fn (x) (/ 20 x)))\n(def g (fn (n) (* n 2)))",
        "(+ (g 1) (d 1))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(d 0)") else {
        panic!()
    };
    assert_eq!(ds[0].path.as_deref(), Some("d/body/fn-body"), "{ds:?}");
    let hint = ds[0].hint.as_deref().unwrap_or("");
    assert!(hint.contains("in d: (/ 10 x)"), "{ds:?}");
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(d2 0)") else {
        panic!()
    };
    assert!(
        ds[0].hint.as_deref().unwrap_or("").contains("in d2"),
        "{ds:?}"
    );
}

#[test]
fn a_closure_from_the_paused_heap_that_does_io_is_refused() {
    let (cb, mut s, _, e) = session_cb(
        "(def ap (fn (h) (h 1)))",
        "(ap (fn (x) (let ((u (println \"hi\"))) x)))",
    );
    s.set_breaks(vec![brk(&cb, 1, "ap")]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(r.stdout, "");
    // `h`'s row is `ap`'s row variable: open, with no labels, so the expression passes the
    // static check, and the print is refused only when it is reached.
    let site = s.frame_site(None, 0).unwrap();
    let (mh, mi) = site.member.unwrap();
    let cx = cb.eval_context().unwrap();
    let p = cb
        .debug_probe(&cx, ProbeAt::Member(mh, mi), site.node, "(h 2)")
        .unwrap();
    assert!(p.effects.is_empty(), "{:?}", p.effects);
    let r = eval_at(&cb, &e, &mut s, 0, "(h 2)");
    assert!(matches!(r, Err(DebugError::Effect(_))), "{r:?}");
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(r.stdout, "hi\n", "the refused print did not happen");
}

#[test]
fn async_and_writes_to_old_arrays_are_refused() {
    let (cb, mut s, _, e) = session_cb(
        "(def g (fn (a) (+ 0 (array-length a))))",
        "(g (array-new 2 0))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    for x in [
        "(scope (fn (sc) 1))",
        "(scope (fn (sc) (await (spawn (fn () 1) sc))))",
    ] {
        let r = eval_at(&cb, &e, &mut s, 0, x);
        assert!(
            matches!(&r, Err(DebugError::Diagnostics(ds)) if ds[0].code == "debug.eval_effect"),
            "{x}: {r:?}"
        );
    }
    for x in [
        // `a` is an `(Array a)` for a skolem `a`: write its own element back.
        "(array-set! 0 (array-get 0 a) a)",
        "(array-push! (array-get 1 a) a)",
    ] {
        let r = eval_at(&cb, &e, &mut s, 0, x);
        assert!(matches!(r, Err(DebugError::Effect(_))), "{x}: {r:?}");
    }
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(let ((b (array-new 1 0)) (u (array-push! 1 b))) (array-length b))"
        )
        .unwrap(),
        "2"
    );
    // Storing the old array into a new one writes only new state (the container is the last
    // argument, S1).
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(let ((b (array-new 1 a)) (u (array-set! 0 a b)) (v (array-push! a b))) (array-length b))"
        )
        .unwrap(),
        "2"
    );
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);
}

#[test]
fn a_static_refusal_names_every_refused_label_and_runs_nothing() {
    let (cb, mut s, _, e) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(
        &cb,
        &e,
        &mut s,
        0,
        "(let ((u (println \"a\"))) (+ n (now-ms)))",
    ) else {
        panic!()
    };
    assert_eq!(ds[0].code, "debug.eval_effect", "{ds:?}");
    assert_eq!(ds[0].path.as_deref(), Some("expr"), "{ds:?}");
    assert!(ds[0].message.contains("`io` and `async`"), "{ds:?}");
    assert!(
        ds[0]
            .hint
            .as_deref()
            .unwrap_or("")
            .contains("[io exn async]"),
        "{ds:?}"
    );
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(r.stdout, "", "nothing was printed");
}

#[test]
fn exn_div_and_local_st_are_allowed() {
    // `down` recurses on an Int, so it has `div`.
    let (cb, mut s, _, e) = session_cb(
        "(def down (fn (k) (if (< k 1) 0 (down (- k 1)))))\n(def g (fn (n) (* n 2)))",
        "(g 3)",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let (mh, mi) = site.member.unwrap();
    let cx = cb.eval_context().unwrap();
    for (x, label, value) in [
        ("(down n)", Labels::DIV, "0"),
        ("(if (< n 0) (panic \"no\") n)", Labels::EXN, "3"),
        ("(ref-get (ref n))", Labels::ST, "3"),
    ] {
        let p = cb
            .debug_probe(&cx, ProbeAt::Member(mh, mi), site.node, x)
            .unwrap();
        assert!(p.effects.contains(label), "{x}: {}", p.effects);
        assert_eq!(eval_at(&cb, &e, &mut s, 0, x).unwrap(), value, "{x}");
    }
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 6"]);
}

#[test]
fn a_probe_s_type_shows_effect_rows() {
    let (cb, mut s, _, _) = session_cb("(def ap (fn (h x) (h x)))", "(ap (fn (v) (+ v 1)) 2)");
    s.set_breaks(vec![brk(&cb, 1, "ap")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let (mh, mi) = site.member.unwrap();
    let cx = cb.eval_context().unwrap();
    let ty = |x: &str| {
        cb.debug_probe(&cx, ProbeAt::Member(mh, mi), site.node, x)
            .unwrap()
            .type_text
    };
    assert_eq!(ty("(fn (k) (ref (+ k 1)))"), "(-> Int (! [st] (Ref Int)))");
    assert_eq!(ty("(fn (k) (/ 1 k))"), "(-> Int (! [exn] Int))");
    // A parameter's type: its row is the definition's row variable, which occurs once here, so
    // it is elided, as `typeof` prints types.
    assert_eq!(ty("h"), "(-> a b)");
    assert_eq!(ty("(h x)"), "b");
}

#[test]
fn calling_a_parameter_with_its_own_row_and_st_together_is_explained() {
    let (cb, mut s, _, e) = session_cb("(def ap (fn (h) (h 1)))", "(ap (fn (x) (+ x 1)))");
    s.set_breaks(vec![brk(&cb, 1, "ap")]).unwrap();
    s.step(Mode::Continue).unwrap();
    for x in [
        "(let ((r (ref 1))) (h (ref-get r)))",
        "(let ((v (h 1))) (ref-get (ref v)))",
    ] {
        let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, x) else {
            panic!("{x}")
        };
        assert_eq!(ds[0].code, "type.effect_mismatch", "{x}: {ds:?}");
        assert!(
            ds[0].path.as_deref().unwrap_or("").starts_with("expr"),
            "{ds:?}"
        );
        let hint = ds[0].hint.as_deref().unwrap_or("");
        assert!(hint.contains("only known at run time"), "{x}: {ds:?}");
        assert!(hint.contains("separately"), "{x}: {ds:?}");
    }
    // Each on its own runs.
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(h 1)").unwrap(), "2");
    assert_eq!(
        eval_at(&cb, &e, &mut s, 0, "(ref-get (ref 2))").unwrap(),
        "2"
    );
}

#[test]
fn an_effect_is_refused_statically_at_the_entry() {
    let (cb, mut s, _, e) = session_cb("(def g (fn (n) n))", "(+ 0 (g 1))");
    // Paused at the entry's first stop: frame 0 is the entry expression's.
    assert!(s.frame_site(None, 0).unwrap().member.is_none());
    let r = eval_at(&cb, &e, &mut s, 0, "(println \"x\")");
    assert!(
        matches!(&r, Err(DebugError::Diagnostics(ds))
            if ds[0].code == "debug.eval_effect" && ds[0].message.contains("`io`")),
        "{r:?}"
    );
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(g 4)").unwrap(), "4");
}

/// A paused frame's visible locals, with what their values show of their types (D1.5). The
/// body uses every parameter, so the frame still holds each at its entry.
#[test]
fn a_frame_s_locals_have_shapes() {
    let (cb, mut s, _, _) = session_cb(
        "(data (L a) (N) (C a (L a)))\n\
         (def g (fn (x xs ys f r) (Pair x (Pair xs (Pair ys (Pair f r))))))",
        "(g 3 (C (Pair 1 \"s\") (N)) (N) (fn (k) k) (ref 2.5))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let shapes = s.frame_shapes(site).unwrap();
    let names: Vec<&str> = shapes.iter().map(|(n, _)| n.as_str()).collect();
    assert_eq!(names, ["x", "xs", "ys", "f", "r"]);
    assert_eq!(shapes[0].1, Shape::Scalar("Int"));
    let Shape::Ctor {
        index: 1, fields, ..
    } = &shapes[1].1
    else {
        panic!("{:?}", shapes[1].1)
    };
    let Shape::Ctor {
        index: 0,
        fields: pair,
        ..
    } = &fields[0]
    else {
        panic!("{fields:?}")
    };
    assert_eq!(pair, &[Shape::Scalar("Int"), Shape::Scalar("String")]);
    assert!(matches!(&shapes[2].1, Shape::Ctor { index: 0, fields, .. } if fields.is_empty()));
    assert_eq!(shapes[3].1, Shape::Opaque(Opacity::Function));
    assert_eq!(
        shapes[4].1,
        Shape::Holds("Ref", vec![Shape::Scalar("Float")])
    );
}

/// A mutex shows what it holds, and a scope its own type; a task shows nothing (amendment Q3).
#[test]
fn runtime_objects_show_what_their_type_records() {
    let (cb, mut s, _, _) = session_cb(
        "(def g (fn (m sc t) (Pair m (Pair sc t))))",
        "(scope (fn (s) (g (mutex 1) s (spawn (fn () 2) s))))",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let shapes = s.frame_shapes(site).unwrap();
    let shapes: Vec<_> = shapes.into_iter().map(|(_, s)| s).collect();
    assert_eq!(
        shapes,
        [
            Shape::Holds("Mutex", vec![Shape::Scalar("Int")]),
            Shape::Scalar("Scope"),
            Shape::Opaque(Opacity::Object),
        ]
    );
}

/// A long value is read only up to `SHAPE_NODES` nodes; a shadowed binder is not read.
#[test]
fn shapes_are_bounded_and_only_visible_binders_are_read() {
    let (cb, mut s, _, _) = session_cb(
        "(data (L a) (N) (C a (L a)))\n\
         (def build (fn (n acc) (if (< n 1) acc (build (- n 1) (C n acc)))))\n\
         (def k (fn (l) l))\n\
         (def g (fn (x) (let ((x (build 500 (N)))) (k x))))",
        "(g 1)",
    );
    s.set_breaks(vec![brk(&cb, 1, "g")]).unwrap();
    s.step(Mode::Continue).unwrap();
    // Over the call to `build`, into the let's body, where the inner `x` shadows the parameter
    // (an `Int`, so the frame still holds it).
    let mut stops = Vec::new();
    while stops
        .last()
        .is_none_or(|l: &String| !l.ends_with(": (k x)"))
    {
        assert!(stops.len() < 20, "{stops:?}");
        stops.push(at(&s.step(Mode::Next).unwrap()));
    }
    let site = s.frame_site(None, 0).unwrap();
    let shapes = s.frame_shapes(site).unwrap();
    assert_eq!(shapes.len(), 1, "{shapes:?}");
    assert!(matches!(shapes[0].1, Shape::Ctor { .. }), "{shapes:?}");
    /// How many nodes `s` has.
    fn nodes(s: &Shape<(alang_store::Hash, u32)>) -> usize {
        match s {
            Shape::Ctor { fields, .. } => 1 + fields.iter().map(nodes).sum::<usize>(),
            Shape::Holds(_, xs) => 1 + xs.iter().map(nodes).sum::<usize>(),
            _ => 1,
        }
    }
    let n = nodes(&shapes[0].1);
    assert!(n <= alang_types::SHAPE_NODES + 2, "{n}");
    assert!(n >= alang_types::SHAPE_NODES, "{n}");
}

#[test]
fn a_probe_calls_letrec_members() {
    // ev reads the captured n; od captures nothing. A member's value is re-made for the probe
    // from the group closure the frame holds (LR1 FU-1).
    let defs = "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) (> n 0) (od (- k 1))))) \
                (od (fn (k) (if (eq k 0) false (ev (- k 1)))))) (ev n))))";
    // The run checks that it ends with nothing allocated: the re-made closures were released.
    let leaks = || {
        with_config(Config {
            check_leaks: true,
            ..long()
        })
    };
    // Paused in od's body (ev 1 -> od 0): a member's frame sees its siblings and itself.
    let (cb, mut s, _, e) = session_opts(defs, "(ev? 1)", leaks());
    s.set_breaks(vec![brk(&cb, 1, "ev?/body/fn-body/bind[1]/fn-body")])
        .unwrap();
    assert_eq!(
        at(&s.step(Mode::Continue).unwrap()),
        "in ev?: (if (eq k 0) false (ev (- k 1)))"
    );
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(+ k 10)").unwrap(), "10");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(ev 2)").unwrap(), "true");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(ev 3)").unwrap(), "false");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(od 3)").unwrap(), "true");
    // A member as a value, not only as a call's head.
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(let ((g ev) (h od)) (if (g 4) (h 1) false))"
        )
        .unwrap(),
        "true"
    );
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value false"]);
    // Paused in the letrec's body.
    let (cb, mut s, _, e) = session_opts(defs, "(ev? 1)", leaks());
    let r = steps(&mut s, &[Mode::Step; 2]);
    assert_eq!(r[1], "in ev?: (ev n)", "{r:?}");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(ev 4)").unwrap(), "true");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(od 4)").unwrap(), "false");
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value false"]);
    // A closure that captures a member holds its group, and re-makes it too.
    let defs = "(def pk (fn (x) x))\n(def q (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true \
                (od (- k 1))))) (od (fn (k) (if (eq k 0) false (ev (- k 1)))))) \
                (let ((h (fn (x) (+ (pk x) (if (ev x) 1 0))))) (h n)))))";
    let (cb, mut s, _, e) = session_opts(defs, "(q 2)", leaks());
    s.set_breaks(vec![brk(&cb, 1, "pk")]).unwrap();
    s.step(Mode::Continue).unwrap();
    let ts = s.frames().unwrap();
    let local = |n: &str, v: &str| (n.to_string(), v.to_string());
    assert_eq!(
        ts[0].frames[1].locals,
        [local("ev", "<function>"), local("x", "2")]
    );
    assert_eq!(
        eval_at(&cb, &e, &mut s, 1, "(ev (+ x 1))").unwrap(),
        "false"
    );
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 3"]);
}

/// A member that captures heap values (a string and a list): the probe's re-made closures hold
/// them too, and the run still ends with nothing allocated.
#[test]
fn a_probe_calls_a_letrec_member_that_captures_heap_values() {
    let defs = "(data L (N) (C Int L))
                (def len (fn (l) (match l ((N) 0) ((C x r) (+ 1 (len r))))))
                (def gr (fn (s l) (letrec ((f (fn (k) (if (eq k 0) (+ (string-length s) (len l)) \
                (g (- k 1))))) (g (fn (k) (f k)))) (f 1))))";
    let opts = with_config(Config {
        check_leaks: true,
        ..long()
    });
    let (cb, mut s, _, e) = session_opts(
        defs,
        "(gr (string-append \"ab\" \"c\") (C 1 (C 2 (N))))",
        opts,
    );
    s.set_breaks(vec![brk(&cb, 1, "gr/body/fn-body/bind[0]/fn-body")])
        .unwrap();
    assert_eq!(
        at(&s.step(Mode::Continue).unwrap()),
        "in gr: (if (eq k 0) …)"
    );
    s.set_breaks(vec![]).unwrap();
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(f 0)").unwrap(), "5");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "(g 3)").unwrap(), "5");
    assert_eq!(
        eval_at(&cb, &e, &mut s, 0, "(let ((h g)) (h 0))").unwrap(),
        "5"
    );
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 5"]);
}
