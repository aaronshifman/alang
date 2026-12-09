//! `catch-fault` and `within` (N7a): same-task catch points for faults and deadlines.
#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;
use alang_syntax::Diagnostic;

fn cfg(seed: u64) -> Config {
    Config {
        seed,
        max_steps: 50_000_000,
        timeout: Duration::from_secs(60),
        check_leaks: true,
        no_reuse: true,
        ..Config::default()
    }
}

fn run_with(defs: &str, expr: &str, cfg: &Config) -> Result<String, Diagnostic> {
    let mut cb = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        cb.define(defs).unwrap_or_else(|d| panic!("{d:#?}"));
    }
    match eval(&cb, expr, cfg) {
        Ok(e) => Ok(match e.outcome {
            EvalOutcome::Value(v) => v,
            EvalOutcome::Exited(n) => format!("exit {n}"),
        }),
        Err(mut ds) => Err(ds.remove(0)),
    }
}

/// The shown value, `exit N`, or `fault <code>`.
fn outcome(defs: &str, expr: &str, seed: u64) -> String {
    run_with(defs, expr, &cfg(seed)).unwrap_or_else(|d| format!("fault {}", d.code))
}

const ASK: &str = "(effect Ask (ask : (-> Int)))\n";

/// Proto b3's emit handler: each `emit` gives a `Piece` holding the rest of the body.
const OUT: &str = "(effect Out (emit : (-> Int Unit)))\n\
    (data (Step e) (Piece Int (-> Unit (! e (Step e)))) (End))\n\
    (def run-out (fn (body) (handle (let ((u (body unit))) (End)) \
      (emit (b k) (Piece b (fn (u) (k unit)))))))\n";

/// A body suspended at an `ask` (`Kw`), or finished with a `within`'s value (`Fin`).
const KW: &str = "(effect Ask (ask : (-> Int)))\n\
    (data (Kw e) (Kw (-> Int (! e (Kw e)))) (Fin (Option Int)))\n";

/// `(name, defs, expr, expected)`: the expected outcome under every seed in 0..5, with leak
/// checks.
const ROWS: &[(&str, &str, &str, &str)] = &[
    ("ok", "", "(catch-fault (fn () 41))", "(Ok 41)"),
    (
        "panic",
        "",
        "(catch-fault (fn () (panic \"boom\")))",
        "(Err (Pair \"eval.panic\" \"boom\"))",
    ),
    (
        "runtime_fault",
        "",
        "(catch-fault (fn () (/ 1 0)))",
        "(Err (Pair \"eval.div_by_zero\" \"division by zero\"))",
    ),
    // The Ref and the frames holding it are released on the way to the catch point.
    (
        "releases_frames",
        "",
        "(catch-fault (fn () (let ((r (ref 1)) (u (ref-set! 2 r)) (n (ref-get r))) \
         (if (eq n 2) (panic \"held\") n))))",
        "(Err (Pair \"eval.panic\" \"held\"))",
    ),
    (
        "child_scope",
        "",
        "(catch-fault (fn () (scope (fn (s) (let ((a (spawn (fn () (sleep 1000)) s))) \
         (await (spawn (fn () (panic \"c\")) s)))))))",
        "(Err (Pair \"eval.panic\" \"c\"))",
    ),
    // Told to unwind for its child's fault, but not cancelled: it runs on once caught.
    (
        "runs_on_after_child_fault",
        "",
        "(let ((r (catch-fault (fn () (scope (fn (s) (await (spawn (fn () (panic \"c\")) s))))))) \
         (u (sleep 5)) (v (yield unit))) r)",
        "(Err (Pair \"eval.panic\" \"c\"))",
    ),
    // A catch-fault in a scope body doesn't catch a sibling task's fault: the scope raises it.
    (
        "sibling_fault_passes_inner_catch",
        "",
        "(catch-fault (fn () (scope (fn (s) (let ((c (spawn (fn () (panic \"c\")) s))) \
         (catch-fault (fn () (sleep 1000))))))))",
        "(Err (Pair \"eval.panic\" \"c\"))",
    ),
    (
        "not_cancellation",
        "",
        "(timeout 10 (fn () (catch-fault (fn () (sleep 1000)))))",
        "(None)",
    ),
    (
        "not_deadlock",
        "",
        "(catch-fault (fn () (recv (chan 1))))",
        "fault deadlock",
    ),
    ("not_exit", "", "(catch-fault (fn () (exit 3)))", "exit 3"),
    (
        "keeps_user_effects",
        ASK,
        "(handle (catch-fault (fn () (+ (ask) 1))) (ask (k) (k 41)))",
        "(Ok 42)",
    ),
    (
        "keeps_user_effects_fault",
        ASK,
        "(handle (catch-fault (fn () (if (eq (ask) 0) (panic \"zero\") 1))) (ask (k) (k 0)))",
        "(Err (Pair \"eval.panic\" \"zero\"))",
    ),
    // The producer runs under one catch-fault; the body's panic after its first emit happens
    // in the resumption, under the second, which tags it.
    (
        "continuation",
        OUT,
        "(match (catch-fault (fn () (run-out (fn (u) (let ((a (emit 1))) (panic \"late\")))))) \
         ((Err p) (Pair \"outer\" p)) \
         ((Ok (End)) (Pair \"end\" (Pair \"\" \"\"))) \
         ((Ok (Piece b next)) (match (catch-fault (fn () (next unit))) \
           ((Ok s) (Pair \"ok\" (Pair \"\" \"\"))) ((Err p) (Pair \"resumed\" p)))))",
        "(Pair \"resumed\" (Pair \"eval.panic\" \"late\"))",
    ),
    (
        "within_in_time",
        "",
        "(within 100 (fn () (let ((u (sleep 10))) 7)))",
        "(Some 7)",
    ),
    (
        "within_deadline",
        "",
        "(let ((t0 (now-ms)) (r (within 50 (fn () (sleep 1000)))) (t1 (now-ms))) \
         (Pair r (- t1 t0)))",
        "(Pair (None) 50)",
    ),
    ("within_zero", "", "(within 0 (fn () 3))", "(Some 3)"),
    // ms <= 0 has expired already: the first yield point unwinds.
    (
        "within_zero_yield",
        "",
        "(within 0 (fn () (let ((u (yield unit))) 3)))",
        "(None)",
    ),
    (
        "within_negative_yield",
        "",
        "(within -5 (fn () (let ((u (yield unit))) 3)))",
        "(None)",
    ),
    (
        "within_not_sendable",
        "",
        "(match (within 100 (fn () (ref 1))) ((Some r) (ref-get r)) ((None) 0))",
        "1",
    ),
    (
        "within_scope",
        "",
        "(within 50 (fn () (scope (fn (s) (await (spawn (fn () (sleep 1000)) s))))))",
        "(None)",
    ),
    // The child faults at the deadline's instant; it runs first (R10), so the scope raises
    // its fault, which passes the within.
    (
        "within_scope_child_fault",
        "",
        "(within 50 (fn () (scope (fn (s) (let ((c (spawn (fn () (let ((u (sleep 50))) \
         (panic \"c\"))) s))) (sleep 1000))))))",
        "fault eval.panic",
    ),
    (
        "outer_within_passes_catch",
        "",
        "(within 50 (fn () (catch-fault (fn () (sleep 1000)))))",
        "(None)",
    ),
    (
        "outer_within_passes_within",
        "",
        "(within 50 (fn () (within 500 (fn () (sleep 1000)))))",
        "(None)",
    ),
    (
        "inner_within_first",
        "",
        "(within 500 (fn () (within 50 (fn () (sleep 1000)))))",
        "(Some (None))",
    ),
    // Equal deadlines: among withins due at the same instant the outermost wins, as natively;
    // among timeouts the newest expires first.
    (
        "same_instant_within",
        "",
        "(within 50 (fn () (within 50 (fn () (sleep 1000)))))",
        "(None)",
    ),
    (
        "same_instant_timeout",
        "",
        "(timeout 50 (fn () (timeout 50 (fn () (sleep 1000)))))",
        "(Some (None))",
    ),
    // A within and a timeout inside it, due at the same instant: on the virtual clock the
    // timeout's deadline fires first (sched.rs, `schedule`), so the timeout gives (None) and the
    // within (Some (None)). Natively the within wins and gives (None): the two backends differ
    // here, a known gap (not in alang-llvm's tests/catch.rs).
    (
        "same_instant_within_around_timeout",
        "",
        "(within 50 (fn () (timeout 50 (fn () (sleep 1000)))))",
        "(Some (None))",
    ),
    (
        "within_fault_reaches_catch",
        "",
        "(catch-fault (fn () (within 50 (fn () (panic \"p\")))))",
        "(Err (Pair \"eval.panic\" \"p\"))",
    ),
    // The timeout's task is cancelled through the within, whose deadline goes with it.
    (
        "timeout_through_within",
        "",
        "(let ((r (timeout 10 (fn () (within 1000 (fn () (sleep 5000)))))) (u (sleep 2000))) \
         (Pair r (now-ms)))",
        "(Pair (None) 2010)",
    ),
    // A within in a dropped continuation: its deadline passes while suspended, then the drop
    // releases it.
    (
        "within_dropped",
        KW,
        "(let ((g (handle (within 50 (fn () (+ (ask) 1))) (ask (k) (Kw k)) (return (x) (Fin x)))) \
         (u (sleep 100))) (match g ((Kw f) 1) ((Fin x) 2)))",
        "1",
    ),
    (
        "within_not_resumed",
        KW,
        "(handle (within 50 (fn () (+ (ask) 1))) (ask (k) (Some 0)))",
        "(Some 0)",
    ),
    // The deadline passed while the continuation was suspended: the resumed body unwinds at
    // its next yield point.
    (
        "within_resumed_late",
        KW,
        "(let ((g (handle (within 50 (fn () (let ((a (ask)) (u (yield unit))) a))) \
         (ask (k) (Kw k)) (return (x) (Fin x)))) (u (sleep 100))) \
         (match g ((Kw f) (match (f 7) ((Fin x) x) ((Kw h) (Some -1)))) ((Fin x) x)))",
        "(None)",
    ),
    (
        "within_resumed_in_time",
        KW,
        "(let ((g (handle (within 500 (fn () (let ((a (ask)) (u (yield unit))) a))) \
         (ask (k) (Kw k)) (return (x) (Fin x)))) (u (sleep 100))) \
         (match g ((Kw f) (match (f 7) ((Fin x) x) ((Kw h) (Some -1)))) ((Fin x) x)))",
        "(Some 7)",
    ),
    // A spawned task parked on recv wakes for its deadline.
    (
        "within_in_a_task",
        "",
        "(let ((c (chan 1))) (scope (fn (s) (let ((t (spawn (fn () (within 50 (fn () (recv c)))) s))) \
         (let ((v (await t))) (match v ((None) 0) ((Some x) 1)))))))",
        "0",
    ),
    // The Respond shape (N7b B12): a handle inside within and catch-fault returns its
    // continuation out of both; the within's deadline (100) passes before the resume (at 300),
    // and the resumed body, under a new catch-fault, isn't cut by it.
    (
        "handle_escapes_catch_and_within",
        KW,
        "(let ((g (catch-fault (fn () (within 100 (fn () (handle (let ((a (ask)) (u (sleep 10))) (Some (+ a 1))) \
         (ask (k) (Kw k)) (return (x) (Fin x)))))))) (u (sleep 300))) \
         (match g ((Ok (Some (Kw f))) (catch-fault (fn () (match (f 7) ((Fin x) x) ((Kw h) (None)))))) (_ (Ok (Some -1)))))",
        "(Ok (Some 8))",
    ),
    // A fault in the resumed body reaches the resumer's catch-fault, not the one it escaped.
    (
        "handle_escapes_then_faults",
        KW,
        "(let ((g (catch-fault (fn () (within 100 (fn () (handle (let ((a (ask)) (u (sleep 10))) (if (> a 0) (panic \"late\") (Some a))) \
         (ask (k) (Kw k)) (return (x) (Fin x)))))))) (u (sleep 300))) \
         (match g ((Ok (Some (Kw f))) (catch-fault (fn () (match (f 7) ((Fin x) x) ((Kw h) (None)))))) (_ (Ok (Some -1)))))",
        "(Err (Pair \"eval.panic\" \"late\"))",
    ),
    // Never resumed: dropped after the within it escaped has expired (HEAD, abort).
    (
        "handle_escapes_then_dropped",
        KW,
        "(let ((g (catch-fault (fn () (within 100 (fn () (handle (let ((a (ask)) (u (sleep 10))) (Some a)) \
         (ask (k) (Kw k)) (return (x) (Fin x)))))))) (u (sleep 300))) \
         (match g ((Ok (Some (Kw f))) 1) (_ 0)))",
        "1",
    ),
    // A catch-fault inside the body, around the operation, still catches after the resume.
    (
        "user_catch_spans_a_suspension",
        KW,
        "(let ((g (handle (match (catch-fault (fn () (let ((a (ask))) (if (> a 0) (panic \"in\") a)))) \
         ((Ok v) (Some v)) ((Err _) (Some -9))) (ask (k) (Kw k)) (return (x) (Fin x)))) (u (sleep 10))) \
         (match g ((Kw f) (match (f 7) ((Fin x) x) ((Kw h) (None)))) ((Fin x) x)))",
        "(Some -9)",
    ),
    // N7a M10: a within whose deadline passed while its continuation was suspended unwinds at
    // the recv it parks on after the resume, rather than waiting on it.
    (
        "within_expired_while_suspended_unwinds_at_recv",
        KW,
        "(let ((g (handle (within 50 (fn () (let ((a (ask))) (match (recv (chan 1)) ((Some v) v) ((None) a))))) (ask (k) (Kw k)) (return (x) (Fin x)))) \
         (u (sleep 100))) (match g ((Kw f) (match (f 7) ((Fin x) x) ((Kw h) (Some -1)))) ((Fin x) x)))",
        "(None)",
    ),
    // N7a M10: a within 0 in a continuation that is dropped.
    (
        "within_zero_dropped",
        KW,
        "(let ((g (handle (within 0 (fn () (+ (ask) 1))) (ask (k) (Kw k)) (return (x) (Fin x)))) \
         (u (sleep 100))) (match g ((Kw f) 1) ((Fin x) 2)))",
        "1",
    ),
];

fn row(name: &str) -> (&'static str, &'static str, &'static str) {
    let (_, d, e, x) = ROWS
        .iter()
        .find(|r| r.0 == name)
        .unwrap_or_else(|| panic!("no row {name}"));
    (d, e, x)
}

fn check(name: &str) {
    let (defs, expr, want) = row(name);
    assert_eq!(outcome(defs, expr, 0), want, "{name}: {expr}");
}

#[test]
fn catch_fault_returns_ok_for_a_value() {
    check("ok");
}

#[test]
fn catch_fault_catches_panic() {
    check("panic");
}

#[test]
fn catch_fault_catches_a_runtime_fault() {
    check("runtime_fault");
}

#[test]
fn catch_fault_releases_frames() {
    check("releases_frames");
}

#[test]
fn catch_fault_catches_a_fault_in_a_child_scope() {
    check("child_scope");
}

#[test]
fn catch_fault_leaves_the_task_running_after_a_child_fault() {
    check("runs_on_after_child_fault");
}

#[test]
fn catch_fault_in_a_scope_body_does_not_catch_a_sibling_fault() {
    check("sibling_fault_passes_inner_catch");
}

#[test]
fn catch_fault_does_not_catch_cancellation() {
    check("not_cancellation");
}

#[test]
fn catch_fault_does_not_catch_run_wide_faults() {
    let c = Config {
        max_steps: 10_000,
        ..cfg(0)
    };
    let d = run_with(
        "(def spin (fn (n) (spin (+ n 1))))",
        "(catch-fault (fn () (spin 0)))",
        &c,
    )
    .unwrap_err();
    assert_eq!(d.code, "eval.budget_exceeded");
}

#[test]
fn catch_fault_does_not_catch_deadlock() {
    check("not_deadlock");
}

#[test]
fn catch_fault_does_not_catch_exit() {
    check("not_exit");
}

#[test]
fn catch_fault_never_catches_a_stack_overflow() {
    let c = Config {
        max_depth: 1000,
        ..cfg(0)
    };
    let d = run_with(
        "(def deep (fn (n) (+ 1 (deep n))))",
        "(match (catch-fault (fn () (deep 0))) ((Ok n) \"ok\") ((Err (Pair c m)) c))",
        &c,
    )
    .unwrap_err();
    assert_eq!(d.code, "eval.stack_overflow");
    // Nor one raised again by `await` from a spawned task.
    let d = run_with(
        "(def deep (fn (n) (+ 1 (deep n))))",
        "(catch-fault (fn () (scope (fn (s) (await (spawn (fn () (deep 0)) s))))))",
        &c,
    )
    .unwrap_err();
    assert_eq!(d.code, "eval.stack_overflow");
}

/// A task cancelled while its own fault is unwinding is not caught: cancellation stays
/// atomic. `t`'s inner timeout task faults at 10, when `k` cancels `t`. In the seeds where
/// both run before `t`, `t` sees its cancel and the fault together: the fault passes the
/// catch-fault, and `await` re-raises it. Otherwise `t` either caught the fault first (and
/// returned it) or was cancelled first.
#[test]
fn catch_fault_does_not_catch_while_the_task_is_cancelled() {
    let expr = "(scope (fn (s) (let ((t (spawn (fn () (catch-fault (fn () (timeout 1000 (fn () \
                (let ((u (sleep 10))) (/ 1 0))))))) s)) \
                (k (spawn (fn () (let ((u (sleep 10))) (cancel t))) s))) (await t))))";
    let mut seen = std::collections::BTreeSet::new();
    for seed in 0..50 {
        let o = outcome("", expr, seed);
        assert!(
            [
                "(Err (Pair \"eval.div_by_zero\" \"division by zero\"))",
                "fault eval.div_by_zero",
                "fault task.cancelled",
            ]
            .contains(&o.as_str()),
            "seed {seed}: {o}"
        );
        seen.insert(o);
    }
    assert!(seen.contains("fault eval.div_by_zero"), "{seen:?}");
}

fn type_of_f(src: &str) -> String {
    let prog = alang_syntax::parse_program(src).unwrap();
    let checked = alang_types::check_program(&alang_types::Env::new(), &prog)
        .unwrap_or_else(|ds| panic!("{src}: {ds:#?}"));
    let d = checked.defs.iter().find(|d| d.name == "f").unwrap();
    alang_types::type_text(&d.scheme.to_surface())
}

#[test]
fn catch_fault_removes_exn() {
    let t = type_of_f("(def f (fn () (catch-fault (fn () (panic \"x\")))))");
    assert!(!t.contains("exn"), "{t}");
    let t = type_of_f("(def f (fn () (catch-fault (fn () (println \"x\")))))");
    assert!(!t.contains("exn"), "{t}");
    assert!(t.contains("io"), "{t}");
}

#[test]
fn catch_fault_keeps_user_effects() {
    check("keeps_user_effects");
    check("keeps_user_effects_fault");
}

#[test]
fn within_returns_some_in_time() {
    check("within_in_time");
}

#[test]
fn within_unwinds_at_the_deadline() {
    check("within_deadline");
}

#[test]
fn within_zero_completes_without_yield() {
    check("within_zero");
    check("within_zero_yield");
    check("within_negative_yield");
}

#[test]
fn within_needs_no_sendable_result() {
    check("within_not_sendable");
}

#[test]
fn within_unwinds_a_scope_inside() {
    check("within_scope");
}

#[test]
fn within_through_a_scope_whose_child_faulted_ends_in_the_fault() {
    check("within_scope_child_fault");
}

#[test]
fn outer_within_passes_inner_catch() {
    check("outer_within_passes_catch");
    check("outer_within_passes_within");
    check("inner_within_first");
}

#[test]
fn same_instant_withins_outermost_wins_timeouts_newest_first() {
    check("same_instant_timeout");
    check("same_instant_within");
}

/// The interpreter's answer only: natively the within wins (see the row).
#[test]
fn a_timeout_due_with_its_within_fires_first_on_the_virtual_clock() {
    check("same_instant_within_around_timeout");
}

#[test]
fn inner_within_fault_reaches_catch() {
    check("within_fault_reaches_catch");
}

#[test]
fn a_timeout_cancels_through_a_within_and_its_deadline_goes() {
    check("timeout_through_within");
}

#[test]
fn a_within_in_a_dropped_continuation_has_no_effect() {
    check("within_dropped");
    check("within_not_resumed");
}

#[test]
fn a_within_whose_deadline_passed_while_suspended_unwinds_on_resume() {
    check("within_resumed_late");
    check("within_resumed_in_time");
}

#[test]
fn a_within_in_a_spawned_task_expires_while_parked() {
    check("within_in_a_task");
}

#[test]
fn a_continuation_resumes_under_catch_fault() {
    check("continuation");
}

#[test]
fn catch_and_within_are_deterministic_across_seeds() {
    for (name, defs, expr, want) in ROWS {
        for seed in 0..5 {
            assert_eq!(outcome(defs, expr, seed), *want, "{name}, seed {seed}");
        }
    }
}

/// A handle's continuation escapes the within and catch-fault around it and resumes later.
#[test]
fn handle_escapes_catch_and_within() {
    check("handle_escapes_catch_and_within");
}

/// A fault in an escaped continuation reaches the resumer's catch-fault.
#[test]
fn handle_escapes_then_faults() {
    check("handle_escapes_then_faults");
}

/// An escaped continuation dropped after its within expired, never resumed.
#[test]
fn handle_escapes_then_dropped() {
    check("handle_escapes_then_dropped");
}

/// A catch-fault around an operation still catches after the continuation resumes.
#[test]
fn user_catch_spans_a_suspension() {
    check("user_catch_spans_a_suspension");
}

/// A within that expired while suspended unwinds at the recv it parks on after the resume.
#[test]
fn within_expired_while_suspended_unwinds_at_recv() {
    check("within_expired_while_suspended_unwinds_at_recv");
}

/// A within 0 in a dropped continuation.
#[test]
fn within_zero_dropped() {
    check("within_zero_dropped");
}
