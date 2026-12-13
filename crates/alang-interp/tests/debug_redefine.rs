//! Redefining a definition in a paused debug session (debugger D2c, A15, A18, A21): the
//! session runs its edits, and its rewinds and forks keep them.
mod common;

use alang_interp::Config;
use alang_interp::debug::*;
use common::*;

const FG: &str = "(def f (fn (x) (+ x 1)))\n(def g (fn (y) (let ((a (f y))) (let ((b (f a))) b))))";

/// Same-type redefine: the running frame of `f` finishes the old code; the next call of `f`
/// runs the new one (A21).
#[test]
fn the_running_frame_finishes_old_code_and_new_calls_run_new_code() {
    within(|| {
        let (cb, mut s, _, _) = session_cb(FG, "(g 10)");
        let mut r = s.step(Mode::Step).unwrap();
        while !at(&r).starts_with("in f") {
            r = s.step(Mode::Step).unwrap();
        }
        let rl = redefine_in(&cb, &mut s, "f", "(def f (fn (x) (* x 100)))");
        assert!(rl.live);
        assert_eq!(rl.report.unwrap().stop, r.stop);
        // First call: old code, 11; second call: new code, 1100.
        assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 1100");
    });
}

/// A rewind after a redefine runs the new code (A18): snapshot before the first call.
#[test]
fn a_rewind_keeps_the_redirects() {
    within(|| {
        let (cb, mut s, _, _) = session_cb(FG, "(g 10)");
        let snap = s.snapshot().unwrap();
        assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 12");
        let rl = redefine_in(&cb, &mut s, "f", "(def f (fn (x) (* x 2)))");
        assert!(!rl.live, "the run had ended");
        assert!(rl.report.is_none());
        s.rewind(&snap).unwrap();
        assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 40");
    });
}

/// A fork inherits the parent's redirects (A18).
#[test]
fn a_fork_inherits_the_redirects() {
    within(|| {
        let (cb, mut s, _, _) = session_cb(FG, "(g 10)");
        let snap = s.snapshot().unwrap();
        redefine_in(&cb, &mut s, "f", "(def f (fn (x) (* x 2)))");
        let (mut fk, _) = Session::fork(&snap, resume_opts(), false, Default::default(), s.edits());
        assert_eq!(at(&fk.step(Mode::Continue).unwrap()), "value 40");
    });
}

/// At a fault stop the run can't change: not live; the session stays at its fault, and the
/// next rewind runs the fix (B8).
#[test]
fn a_redefine_at_a_fault_applies_at_the_next_rewind() {
    within(|| {
        let (cb, mut s, _, _) =
            session_cb("(def f (fn (x) (/ x 0)))\n(def g (fn (y) (f y)))", "(g 10)");
        let snap = s.snapshot().unwrap();
        let r = s.step(Mode::Continue).unwrap();
        assert!(matches!(r.stop, Stop::Fault { .. }), "{r:?}");
        let rl = redefine_in(&cb, &mut s, "f", "(def f (fn (x) (/ x 2)))");
        assert!(!rl.live);
        // Still paused at the fault: inspectable.
        assert!(!s.frames().unwrap().is_empty());
        s.rewind(&snap).unwrap();
        assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 5");
    });
}

/// A holed body faults `eval.hole` when called, located in the redefined `f` (A15).
#[test]
fn a_holed_body_faults_when_called() {
    within(|| {
        let (cb, mut s, _, _) = session_cb(FG, "(g 10)");
        redefine_in(&cb, &mut s, "f", "(def f (fn (x) ?))");
        let r = s.step(Mode::Continue).unwrap();
        match &r.stop {
            Stop::Fault { code, location, .. } => {
                assert_eq!(code, "eval.hole");
                assert_eq!(location.as_ref().unwrap().name, "f");
            }
            other => panic!("{other:?}"),
        }
    });
}

/// A breakpoint in the new code (a spec on the new member) hits and reports a path there.
#[test]
fn a_breakpoint_on_the_new_member_hits() {
    within(|| {
        let (cb, mut s, _, _) = session_cb(FG, "(g 10)");
        let rl = redefine_in(&cb, &mut s, "f", "(def f (fn (x) (let ((k 7)) (* x k))))");
        assert!(rl.live);
        let r = s.edits().redefinition_by_name("f").unwrap().clone();
        let t = alang_store::debug_break_in(&r.map, r.new, "f", "f/body/fn-body/let-body").unwrap();
        s.set_breaks(vec![BreakSpec {
            id: 1,
            member: t.member,
            at: t.at,
            node: t.node,
            when: None,
        }])
        .unwrap();
        let hit = s.step(Mode::Continue).unwrap();
        assert_eq!(hit.breakpoint.as_ref().map(|h| h.id), Some(1));
        assert!(at(&hit).starts_with("in f"), "{}", at(&hit));
    });
}

/// A conditional breakpoint typed before a live redefine: its typed condition is dropped
/// with the old program (B9), and typed again, here by a typer that refuses, so the hit
/// carries the error instead of reusing the old condition.
#[test]
fn a_redefine_drops_the_typed_conditions() {
    within(|| {
        let (cb, mut s, _, e) = session_cb(FG, "(g 10)");
        s.set_breaks(vec![brk_when(&cb, 1, "f", "(> x 0)")])
            .unwrap();
        let hit = s.step_with(Mode::Continue, &mut typer(&cb)).unwrap();
        assert_eq!(
            hit.breakpoint.as_ref().map(|h| (h.id, h.error.is_none())),
            Some((1, true))
        );
        let rl = redefine_in(
            &cb,
            &mut s,
            "g",
            FG.lines()
                .nth(1)
                .unwrap()
                .replace("(f a)", "(f (f a))")
                .as_str(),
        );
        assert!(rl.live);
        // The paused frame of `g` is the old code; its second call of `f` hits again.
        let hit = s.step(Mode::Continue).unwrap();
        let error = hit.breakpoint.and_then(|h| h.error).expect("typed again");
        assert_eq!(error[0].code, "debug.no_typer");
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "11");
    });
}

/// Leak check: a redefined run releases everything (check_leaks), and a snapshot of another
/// session is still refused.
#[test]
fn edits_keep_the_heap_clean_and_snapshots_their_own() {
    within(|| {
        let opts = with_config(Config {
            check_leaks: true,
            ..long()
        });
        let (cb, mut s, _, _) = session_opts(FG, "(g 10)", opts.clone());
        redefine_in(&cb, &mut s, "f", "(def f (fn (x) (* x 2)))");
        assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 40");
        let (_, mut other, _, _) = session_opts(FG, "(g 10)", opts);
        let snap = other.snapshot().unwrap();
        let mut s2 = session_cb(FG, "(g 1)").1;
        assert!(
            matches!(s2.rewind(&snap), Err(DebugError::Diagnostics(ds)) if ds[0].code == "debug.no_snapshot")
        );
    });
}

/// A CAF redefined while paused, after it was computed, and before: a global the new
/// program appended is there to be computed (B8: restore onto a larger program).
#[test]
fn a_caf_redefined_live_is_computed_on_the_larger_program() {
    within(|| {
        let opts = with_config(Config {
            check_leaks: true,
            ..long()
        });
        let (cb, mut s, _, _) = session_opts(
            "(def k (+ 1 2))\n(def m (fn (n) (* n k)))",
            "(m 2)",
            opts.clone(),
        );
        let rl = redefine_in(&cb, &mut s, "k", "(def k (+ 2 3))");
        assert!(rl.live);
        assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 10");
        // After it was computed (A22 g): the value a local holds is kept; a new read computes
        // the new definition.
        let (cb, mut s, _, e) = session_opts(
            "(def k (+ 1 2))\n(def m (fn (n) (let ((a k)) (let ((b k)) (+ a (* n b))))))",
            "(m 2)",
            opts,
        );
        let mut r = s.step(Mode::Step).unwrap();
        while !(at(&r).starts_with("in m") && eval_at(&cb, &e, &mut s, 0, "a").is_ok()) {
            r = s.step(Mode::Step).unwrap();
        }
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "a").unwrap(), "3");
        let rl = redefine_in(&cb, &mut s, "k", "(def k (+ 2 3))");
        assert!(rl.live);
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "a").unwrap(), "3");
        // a = 3 kept, b = 5 computed anew: 3 + 2 * 5.
        assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 13");
    });
}

/// A fork and its parent share edits but not a lineage (D2c B10): once their edits diverge
/// they may number new functions alike, so neither rewinds to the other's snapshots.
#[test]
fn a_fork_and_its_parent_rewind_only_to_their_own_snapshots() {
    within(|| {
        let (_, mut s, _, _) = session_cb(FG, "(g 10)");
        let snap = s.snapshot().unwrap();
        let (mut fk, _) = Session::fork(&snap, resume_opts(), false, Default::default(), s.edits());
        let refused = |r: Result<Rewound, DebugError>| matches!(r, Err(DebugError::Diagnostics(ds)) if ds[0].code == "debug.no_snapshot");
        assert!(refused(fk.rewind(&snap)));
        let theirs = fk.snapshot().unwrap();
        assert!(refused(s.rewind(&theirs)));
        // Each still rewinds to its own.
        assert!(s.rewind(&snap).is_ok());
        assert!(fk.rewind(&theirs).is_ok());
    });
}

/// `debug_eval` in a frame of the new code sees its locals (B3).
#[test]
fn eval_types_in_a_frame_of_new_code() {
    within(|| {
        let (cb, mut s, _, e) = session_cb(FG, "(g 10)");
        redefine_in(&cb, &mut s, "f", "(def f (fn (x) (let ((k 7)) (* x k))))");
        let mut r = s.step(Mode::Step).unwrap();
        while !(at(&r).starts_with("in f") && eval_at(&cb, &e, &mut s, 0, "k").is_ok()) {
            r = s.step(Mode::Step).unwrap();
        }
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "(+ k x)").unwrap(), "17");
    });
}

/// A conditional breakpoint on the new member is typed there (B3, B11's interp half): it
/// hits at the call whose `x` passes, with no error.
#[test]
fn a_condition_types_in_new_code() {
    within(|| {
        let (cb, mut s, _, e) = session_cb(FG, "(g 10)");
        redefine_in(&cb, &mut s, "f", "(def f (fn (x) (let ((k 7)) (* x k))))");
        let r = s.edits().redefinition_by_name("f").unwrap().clone();
        let t = alang_store::debug_break_in(&r.map, r.new, "f", "f/body/fn-body/let-body").unwrap();
        s.set_breaks(vec![BreakSpec {
            id: 1,
            member: t.member,
            at: t.at,
            node: t.node,
            when: Some("(> x 50)".into()),
        }])
        .unwrap();
        let mut ty = typer_for(&cb, s.edits());
        let hit = s.step_with(Mode::Continue, &mut ty).unwrap();
        assert_eq!(
            hit.breakpoint.as_ref().map(|h| (h.id, h.error.is_none())),
            Some((1, true)),
            "{hit:?}"
        );
        // The second call: 10 * 7.
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "x").unwrap(), "70");
    });
}

/// A watch set in new code, and a fork override in a frame of new code.
#[test]
fn watch_and_fork_overrides_work_in_new_code() {
    within(|| {
        let (cb, mut s, _, e) = session_cb(
            "(def f (fn (r) (ref-set! 1 r)))\n\
             (def g (fn (y) (let ((r (ref y))) (let ((u (f r))) (ref-get r)))))",
            "(g 10)",
        );
        redefine_in(
            &cb,
            &mut s,
            "f",
            "(def f (fn (r) (let ((n 5)) (ref-set! n r))))",
        );
        let mut r = s.step(Mode::Step).unwrap();
        while !(at(&r).starts_with("in f") && eval_at(&cb, &e, &mut s, 0, "n").is_ok()) {
            r = s.step(Mode::Step).unwrap();
        }
        watch_at(&cb, &e, &mut s, 0, "r", None).unwrap();
        let snap = s.snapshot().unwrap();
        let w = s.step(Mode::Continue).unwrap();
        assert!(matches!(w.stop, Stop::Watched { .. }), "{w:?}");
        assert_eq!(at(&s.step(Mode::Continue).unwrap()), "value 5");
        let (mut fk, _) = Session::fork(&snap, resume_opts(), false, Default::default(), s.edits());
        set_local(&cb, &e, &mut fk, "n", "9").unwrap();
        let w = fk.step(Mode::Continue).unwrap();
        assert!(matches!(w.stop, Stop::Watched { .. }), "{w:?}");
        assert_eq!(at(&fk.step(Mode::Continue).unwrap()), "value 9");
    });
}

/// New code alpha-equal to a stored member is that member (its hash): its frames are
/// located, and probes typed, in the stored code, with the stored names (B3, B7).
#[test]
fn new_code_equal_to_a_stored_member_types_as_that_member() {
    within(|| {
        let (cb, mut s, _, e) = session_cb(
            "(def dbl (fn (y) (* y 2)))\n(def f (fn (x) (+ x 1)))\n(def g (fn (z) (+ (dbl z) (f z))))",
            "(g 10)",
        );
        redefine_in(&cb, &mut s, "f", "(def f (fn (x) (* x 2)))");
        let mut r = s.step(Mode::Step).unwrap();
        while !at(&r).starts_with("in dbl") {
            r = s.step(Mode::Step).unwrap();
        }
        assert_eq!(eval_at(&cb, &e, &mut s, 0, "(+ y 1)").unwrap(), "11");
    });
}
