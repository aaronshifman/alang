//! Breakpoints at any node path (debugger D2a, B1–B3).
mod common;

use alang_interp::debug::*;
use common::*;

const F: &str = "(def g (fn (n) (* n 2)))\n(def f (fn (x) (if (< x 2) (g x) (+ (g x) 1))))";

/// The breakpoint a stop reports, by id.
fn hit(r: &Report) -> Option<u32> {
    r.breakpoint.as_ref().map(|h| h.id)
}

#[test]
fn a_breakpoint_deep_inside_a_body_stops_there() {
    let (cb, mut s, _, _) = session_cb(F, "(+ (f 1) (f 5))");
    s.set_breaks(vec![brk(&cb, 1, "f/body/fn-body/else/arg[0]/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(at(&r), "in f: x");
    assert_eq!(r.breakpoint, Some(BreakHit { id: 1, error: None }));
    // Only the else branch's call: (f 1) takes the then branch and never stops.
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 13"]);
}

#[test]
fn breakpoints_survive_a_pause_and_resume() {
    let (cb, mut s, _, _) = session_cb(F, "(+ (f 3) (f 4))");
    s.set_breaks(vec![brk(&cb, 1, "f/body/fn-body/else")])
        .unwrap();
    use Mode::*;
    let r = steps(&mut s, &[Continue, Step, Next, Continue, Continue]);
    assert_eq!(r[0], "in f: (+ (g x) 1)");
    assert_eq!(r[1], "in f: (g x)");
    assert_eq!(r[2], "in expr: (f 4)");
    assert_eq!(r[3], "in f: (+ (g x) 1)");
    assert_eq!(r[4], "value 16");
}

#[test]
fn a_bare_name_is_the_entry_breakpoint_and_set_breaks_replaces() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    s.set_breaks(vec![brk(&cb, 3, "g")]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!(at(&r), "in g: (* n 2)");
    assert_eq!(hit(&r), Some(3));
    s.set_breaks(vec![]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
}

#[test]
fn a_stop_the_mode_makes_anyway_is_not_labelled() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    s.set_breaks(vec![brk(&cb, 1, "f")]).unwrap();
    // The body: step stops there anyway.
    let r = s.step(Mode::Step).unwrap();
    assert_eq!(at(&r), "in f: (if (< x 2) (g x) (+ (g x) 1))");
    assert_eq!(r.breakpoint, None);
    // A stop only the breakpoint makes is labelled; the next stop is not.
    s.set_breaks(vec![brk(&cb, 2, "g/body/fn-body/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: n", Some(2)));
    let r = s.step(Mode::Step).unwrap();
    assert_eq!(r.breakpoint, None, "{r:?}");
}

#[test]
fn a_breakpoint_stops_in_a_spawned_task_and_in_next() {
    let defs = "(def g (fn (n) (* n 2)))\n\
                (def go (fn (u) (scope (fn (s) (let ((a (spawn (fn () (g 1)) s))) (await a))))))";
    let (cb, mut s, _, _) = session_cb(defs, "(go unit)");
    s.set_breaks(vec![brk(&cb, 1, "g/body/fn-body")]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    let Stop::Paused(l) = &r.stop else {
        panic!("{r:?}")
    };
    assert_ne!(l.task, 0, "{l:?}");
    assert_eq!(l.text.as_deref(), Some("(* n 2)"));
    assert_eq!(hit(&r), Some(1));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 2"]);

    // `next` over a call stops inside it at a breakpoint.
    let (cb, mut s, first, _) = session_cb(F, "(f 5)");
    assert_eq!(at(&first), "in expr: (f 5)");
    s.set_breaks(vec![brk(&cb, 1, "g/body/fn-body/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Next).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: n", Some(1)));
}

#[test]
fn a_let_of_two_bindings_stops_once() {
    let (cb, mut s, _, _) = session_cb(
        "(def h (fn (x) (+ 1 (let ((a (+ x 1)) (b 2)) (+ a b)))))",
        "(h 1)",
    );
    s.set_breaks(vec![brk(&cb, 1, "h/body/fn-body/arg[1]")])
        .unwrap();
    let r = steps(&mut s, &[Mode::Continue, Mode::Continue]);
    assert_eq!(r, ["in h: (let ((a (+ x 1)) (b 2)) (+ a b))", "value 5"]);
}

#[test]
fn a_multi_parameter_lambda_stops_where_its_closure_is_built() {
    let defs = "(def m (fn (x) (let ((k (fn (a b) (+ a b)))) (+ (k x 1) (k x 2)))))";
    let (cb, mut s, _, _) = session_cb(defs, "(m 1)");
    s.set_breaks(vec![brk(&cb, 1, "m/body/fn-body/bind[0]")])
        .unwrap();
    // Not where the closure is called: its inner lambda begins inside the closure.
    let r = steps(&mut s, &[Mode::Continue, Mode::Continue]);
    assert_eq!(r, ["in m: (fn (a b) (+ a b))", "value 5"]);
    // A node in the closure's body stops in the closure, on every call.
    let (cb, mut s, _, _) = session_cb(defs, "(m 1)");
    s.set_breaks(vec![brk(&cb, 1, "m/body/fn-body/bind[0]/fn-body")])
        .unwrap();
    let r = steps(&mut s, &[Mode::Continue, Mode::Continue, Mode::Continue]);
    assert_eq!(r, ["in m: (+ a b)", "in m: (+ a b)", "value 5"]);
}

#[test]
fn a_constants_body_and_its_nodes_stop_in_its_initializer() {
    let defs = "(def c (+ 1 2))\n(def f (fn (x) (+ x c)))";
    let (cb, mut s, _, _) = session_cb(defs, "(f 1)");
    let t = cb
        .debug_break_at(&cb.eval_context().unwrap(), "c/body")
        .unwrap();
    assert_eq!(t.at, BreakAt::Nodes(vec![0]));
    s.set_breaks(vec![brk(&cb, 1, "c/body"), brk(&cb, 2, "c/body/arg[1]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in c: (+ 1 2)", Some(1)));
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in c: 2", Some(2)));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 4"]);
}

#[test]
fn two_breakpoints_at_one_mark_make_one_stop() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    s.set_breaks(vec![brk(&cb, 1, "g"), brk(&cb, 2, "g/body/fn-body")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: (* n 2)", Some(1)));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
}

/// B2's safeguard: one breakpoint naming two nodes that begin at one pc stops there once, and a
/// stop the step's mode makes at the first passes the second. `debug_break_at` keeps only
/// outermost nodes, which rarely share a pc, so the spec names `g`'s body call and its `n` by
/// hand.
#[test]
fn one_breakpoint_with_two_marks_at_one_pc_stops_once() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    let g = member(&cb, "g");
    let map = cb.source_map(&g.0, g.1).unwrap();
    let (call, n) = (
        map.nodes_at("g/body/fn-body")[0],
        map.nodes_at("g/body/fn-body/arg[0]")[0],
    );
    let both = BreakSpec {
        at: BreakAt::Nodes(vec![call, n]),
        ..brk(&cb, 1, "g/body/fn-body")
    };
    s.set_breaks(vec![both.clone()]).unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: (* n 2)", Some(1)));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);

    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    s.set_breaks(vec![brk(&cb, 2, "f/body/fn-body/else/arg[0]"), both])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in f: (g x)", Some(2)));
    // `step` stops at the call anyway (unlabelled); the breakpoint's `n` there passes.
    let r = s.step(Mode::Step).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: (* n 2)", None));
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
}

#[test]
fn a_breakpoint_stops_inside_a_finish() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    assert_eq!(
        steps(&mut s, &[Mode::Step]),
        ["in f: (if (< x 2) (g x) (+ (g x) 1))"]
    );
    s.set_breaks(vec![brk(&cb, 1, "g/body/fn-body/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Finish).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in g: n", Some(1)));
}

/// A breakpoint replaced by an equal one while paused at it still passes its other marks at
/// that pc (`set_breaks` keeps what was consulted where).
#[test]
fn set_breaks_while_paused_keeps_the_pc_s_consulted_breakpoints() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    let g = member(&cb, "g");
    let map = cb.source_map(&g.0, g.1).unwrap();
    let both = BreakSpec {
        at: BreakAt::Nodes(vec![
            map.nodes_at("g/body/fn-body")[0],
            map.nodes_at("g/body/fn-body/arg[0]")[0],
        ]),
        ..brk(&cb, 1, "g/body/fn-body")
    };
    s.set_breaks(vec![both.clone()]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["in g: (* n 2)"]);
    s.set_breaks(vec![both]).unwrap();
    assert_eq!(steps(&mut s, &[Mode::Continue]), ["value 11"]);
}

/// Breakpoints set while paused apply to the marks still to come at the paused pc.
#[test]
fn breakpoints_set_while_paused_apply_at_the_same_pc() {
    let (cb, mut s, _, _) = session_cb(F, "(f 5)");
    assert_eq!(
        steps(&mut s, &[Mode::Step]),
        ["in f: (if (< x 2) (g x) (+ (g x) 1))"]
    );
    s.set_breaks(vec![brk(&cb, 1, "f/body/fn-body/cond/arg[0]")])
        .unwrap();
    let r = s.step(Mode::Continue).unwrap();
    assert_eq!((at(&r).as_str(), hit(&r)), ("in f: x", Some(1)));
}
