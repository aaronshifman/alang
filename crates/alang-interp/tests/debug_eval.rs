//! `debug_eval`: pure expressions evaluated in a paused frame (debugger spec §3, A13–A15).
#![allow(clippy::result_large_err)]

mod common;

use alang_interp::debug::*;
use alang_interp::*;
use alang_store::{Codebase, ProbeAt};
use common::*;

/// Evaluates `expr` in frame `frame` (from the innermost) of the paused task, the way the
/// front ends do: probe, extend the session's program, run in the paused heap.
fn eval_at(
    cb: &Codebase,
    entry: &Entry,
    s: &mut Session,
    frame: usize,
    expr: &str,
) -> Result<String, DebugError> {
    let site = s.frame_site(None, frame)?;
    let cx = cb.eval_context().unwrap();
    let at = match site.member {
        Some((h, i)) => ProbeAt::Member(h, i),
        None => ProbeAt::Entry(&entry.0, &entry.1),
    };
    let probe = cb
        .debug_probe(&cx, at, site.node, expr)
        .map_err(DebugError::Diagnostics)?;
    let cfg = Config::default();
    let ext = prepare_extension(
        cb,
        &cx,
        s.program(),
        &probe.def,
        &cfg,
        &mut Budget::new(&cfg),
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .map_err(DebugError::Diagnostics)?;
    s.eval(None, frame, ext, probe.scope)
}

#[test]
fn eval_reads_locals_and_calls_definitions() {
    let (cb, mut s, _, e) = session_cb(
        "(def g (fn (n) (* n 2)))\n(def f (fn (x) (let ((y (+ x 1))) (+ 0 (g y)))))",
        "(+ 0 (f 5))",
    );
    s.set_break(member(&cb, "g"), true).unwrap();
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
    s.set_break(member(&cb, "ap"), true).unwrap();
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
    s.set_break(member(&cb, "g"), true).unwrap();
    s.step(Mode::Continue).unwrap(); // in g: n is a Ref made before the eval
    for x in ["(println \"x\")", "(ref-set! n 2)", "(now-ms)"] {
        let r = eval_at(&cb, &e, &mut s, 0, x);
        assert!(matches!(r, Err(DebugError::Effect(_))), "{x}: {r:?}");
    }
    // Local state is allowed.
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(let ((r (ref 1)) (u (ref-set! r 5))) (ref-get r))"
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
    s.set_break(member(&cb, "g"), true).unwrap();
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

#[test]
fn a_polymorphic_local_keeps_its_type() {
    let (cb, mut s, _, e) = session_cb("(def id : (forall (a) (-> a a)) (fn (x) x))", "(id 3)");
    s.set_break(member(&cb, "id"), true).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(+ x 1)") else {
        panic!()
    };
    assert!(ds[0].code.starts_with("type."), "{ds:?}");
}

#[test]
fn an_inferred_polymorphic_definition_keeps_its_type() {
    let (cb, mut s, _, e) = session_cb("(def id (fn (x) x))", "(id \"s\")");
    s.set_break(member(&cb, "id"), true).unwrap();
    s.step(Mode::Continue).unwrap();
    let Err(DebugError::Diagnostics(ds)) = eval_at(&cb, &e, &mut s, 0, "(+ x 1)") else {
        panic!()
    };
    assert!(ds[0].code.starts_with("type."), "{ds:?}");
    assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "\"s\"");
}

#[test]
fn a_moved_local_is_unavailable() {
    // `s` is consumed by the call to g (its last use), so f's frame no longer owns it.
    let (cb, mut sess, _, e) = session_cb(
        "(def g (fn (t) (string-length t)))\n(def f (fn (s) (+ 0 (g s))))",
        "(+ 0 (f \"abc\"))",
    );
    sess.set_break(member(&cb, "g"), true).unwrap();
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
    s.set_break(member(&cb, "g"), true).unwrap();
    s.step(Mode::Continue).unwrap();
    let r = eval_at(&cb, &e, &mut s, 9, "1");
    assert!(matches!(r, Err(DebugError::BadFrame(_))), "{r:?}");
}

#[test]
fn a_probe_reports_its_type() {
    let (cb, mut s, _, _) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    s.set_break(member(&cb, "g"), true).unwrap();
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
}

#[test]
fn a_fault_in_the_expression_is_reported_and_the_session_goes_on() {
    let (cb, mut s, _, e) = session_cb("(def g (fn (n) (* n 2)))", "(g 1)");
    s.set_break(member(&cb, "g"), true).unwrap();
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
    s.set_break(member(&cb, "g"), true).unwrap();
    s.step(Mode::Continue).unwrap();
    assert_eq!(
        eval_at(
            &cb,
            &e,
            &mut s,
            0,
            "(let ((r (ref 1)) (u (ref-set! r 5))) (ref-get r))"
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
    s.set_break(member(&cb, "g"), true).unwrap();
    s.step(Mode::Continue).unwrap();
    let site = s.frame_site(None, 0).unwrap();
    let (h, i) = site.member.unwrap();
    let cx = cb.eval_context().unwrap();
    let p = cb
        .debug_probe(&cx, ProbeAt::Member(h, i), site.node, "(fn (z) z)")
        .unwrap();
    assert_eq!(p.type_text, "(-> Unit Unit)");
}
