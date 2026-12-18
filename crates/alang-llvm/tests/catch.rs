#![allow(clippy::result_large_err)]
//! N7a: native `catch-fault` and `within`, against the interpreter. Every row of the
//! interpreter's table (alang-interp/tests/catch.rs) as a native program, run under 1 and 8
//! workers with the leak check (ALANG_CHECK_LEAKS=1).
//!
//! The interpreter runs on a virtual clock, the native runtime on a real one, so the rows that
//! print times print whether enough time passed instead. Among withins due at the same instant
//! the outermost wins in both (`same_instant_withins`).

mod support;
use alang_interp::{EvalOutcome, eval};
use support::*;

const ASK: &str = "(effect Ask (ask : (-> Int)))\n";

/// Proto b3's emit handler: each `emit` gives a `Piece` holding the rest of the body.
const OUT: &str = "(effect Out (emit : (-> Int Unit)))\n\
    (data (Step e) (Piece Int (-> Unit (! e (Step e)))) (End))\n\
    (def run-out (fn (body) (handle (let ((u (body unit))) (End)) \
      (emit (b k) (Piece b (fn (u) (k unit)))))))\n";

/// A body suspended at an `ask` (`Kw`), or finished with a `within`'s value (`Fin`).
const KW: &str = "(effect Ask (ask : (-> Int)))\n\
    (data (Kw e) (Kw (-> Int (! e (Kw e)))) (Fin (Option Int)))\n";

/// `(name, defs, expr, expected)`: the interpreter's rows, as `show` prints them. A row whose
/// expression differs from the interpreter's table says why.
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
    (
        "runs_on_after_child_fault",
        "",
        "(let ((r (catch-fault (fn () (scope (fn (s) (await (spawn (fn () (panic \"c\")) s))))))) \
         (u (sleep 5)) (v (yield unit))) r)",
        "(Err (Pair \"eval.panic\" \"c\"))",
    ),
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
    // The interpreter's row prints the elapsed time, 50 on its virtual clock: here, that at least
    // 50 ms passed.
    (
        "within_deadline",
        "",
        "(let ((t0 (now-ms)) (r (within 50 (fn () (sleep 1000)))) (t1 (now-ms))) \
         (Pair r (>= (- t1 t0) 50)))",
        "(Pair (None) true)",
    ),
    ("within_zero", "", "(within 0 (fn () 3))", "(Some 3)"),
    (
        "within_huge",
        "",
        "(within 4611686018427387903 (fn () (let ((u (yield unit))) 1)))",
        "(Some 1)",
    ),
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
    // Among withins due at the same instant the outermost wins.
    (
        "same_instant_within",
        "",
        "(within 50 (fn () (within 50 (fn () (sleep 1000)))))",
        "(None)",
    ),
    (
        "within_fault_reaches_catch",
        "",
        "(catch-fault (fn () (within 50 (fn () (panic \"p\")))))",
        "(Err (Pair \"eval.panic\" \"p\"))",
    ),
    // The interpreter's row prints `now-ms`, 2010 on its virtual clock: here, that at least that
    // much time passed. The within's deadline (at 1000) must be gone with it, or its timer would
    // fire into a freed record during the 2000 ms sleep.
    (
        "timeout_through_within",
        "",
        "(let ((r (timeout 10 (fn () (within 1000 (fn () (sleep 5000)))))) (u (sleep 2000))) \
         (Pair r (>= (now-ms) 2010)))",
        "(Pair (None) true)",
    ),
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

/// `main` printing `expr`.
fn program(defs: &str, expr: &str) -> String {
    format!("{defs}(def main (fn () (println (show {expr}))))")
}

/// `src` prints `want` (and a newline) in the interpreter, and natively under 1 and 8 workers
/// with the leak check and an empty stderr (net.rs's `same_output`).
fn same_output(src: &str, want: &str) {
    let c = codebase(src);
    let want = format!("{want}\n");
    assert_eq!(interp(&c), Ok(want.clone()), "interpreter: {src}");
    let b = build_main(&c);
    for threads in [1, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            (want.as_str(), "", 0),
            "ALANG_THREADS={threads}: {src}"
        );
    }
}

fn check(name: &str) {
    if !have_clang() {
        return;
    }
    let (defs, expr, want) = row(name);
    same_output(&program(defs, expr), want);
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
fn catch_fault_does_not_catch_deadlock() {
    if !have_clang() {
        return;
    }
    faults_alike(
        &program("", "(catch-fault (fn () (recv (chan 1))))"),
        "deadlock",
    );
}

#[test]
fn catch_fault_does_not_catch_exit() {
    if !have_clang() {
        return;
    }
    let c = codebase("(def main (fn () (println (show (catch-fault (fn () (exit 3)))))))");
    let e = eval(&c, "(main unit)", &interp_config()).unwrap();
    assert_eq!(e.outcome, EvalOutcome::Exited(3));
    let b = build_main(&c);
    for threads in [1, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            ("", "", 3),
            "{threads}"
        );
    }
}

#[test]
fn catch_fault_keeps_user_effects() {
    check("keeps_user_effects");
    check("keeps_user_effects_fault");
}

#[test]
fn a_continuation_resumes_under_catch_fault() {
    check("continuation");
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

/// The interpreter's row has the child fault at the deadline's instant, where its R10 order
/// lets the child run first. On a real clock that instant is a race, so here the child faults
/// well before the deadline: the scope raises its fault, which passes the within.
#[test]
fn within_through_a_scope_whose_child_faulted_ends_in_the_fault() {
    if !have_clang() {
        return;
    }
    faults_alike(
        &program(
            "",
            "(within 200 (fn () (scope (fn (s) (let ((c (spawn (fn () (let ((u (sleep 10))) \
             (panic \"c\"))) s))) (sleep 1000))))))",
        ),
        "eval.panic",
    );
}

#[test]
fn outer_within_passes_inner_catch() {
    check("outer_within_passes_catch");
    check("outer_within_passes_within");
    check("inner_within_first");
}

// The interpreter's `same_instant_timeout` row has no native version: it is timeout's own
// behaviour from before N7a, and two deadlines at one instant are a race on the real clock.

/// Two `within`s with the same deadline: among withins due at the same instant the outermost
/// wins, in the interpreter (which expires them together) and natively (the outer one was armed
/// first, at a deadline no later, and a yield point unwinds to the outermost expired one).
#[test]
fn same_instant_withins() {
    check("same_instant_within");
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

/// A cancelled task's fault is not caught: `t`'s inner timeout task faults at 10, when `k`
/// cancels `t`. Natively the order is a race, so any of the interpreter's three outcomes may come.
#[test]
fn catch_fault_under_cancel_ends_in_an_allowed_outcome() {
    if !have_clang() {
        return;
    }
    let src = "(def main (fn () (let ((r (scope (fn (s) (let ((t (spawn (fn () (catch-fault (fn () \
               (timeout 1000 (fn () (let ((u (sleep 10))) (/ 1 0))))))) s)) \
               (k (spawn (fn () (let ((u (sleep 10))) (cancel t))) s))) (await t)))))) \
               (println (show r)))))";
    let b = build_main(&codebase(src));
    for threads in [1, 8] {
        for _ in 0..5 {
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            let ok = (r.code == 0
                && r.stdout == "(Err (Pair \"eval.div_by_zero\" \"division by zero\"))\n"
                && r.stderr.is_empty())
                || (r.code == 101
                    && r.stdout.is_empty()
                    && (r.stderr.starts_with("error[eval.div_by_zero]: ")
                        || r.stderr.starts_with("error[task.cancelled]: "))
                    && r.stderr.lines().count() == 1);
            assert!(ok, "{threads}: {} {} {}", r.code, r.stdout, r.stderr);
        }
    }
}

/// A panic at the bottom of a 10,000-deep recursion, each frame holding a Ref: the catch
/// releases every frame of its segment (the leak check), and does it again on a reused stack.
#[test]
fn a_catch_inside_a_deep_recursion_unwinds_the_whole_segment() {
    if !have_clang() {
        return;
    }
    let defs = "(def deep (fn (n) (if (eq n 0) (panic \"bottom\") \
                 (let ((r (ref n))) (+ (ref-get r) (deep (- n 1)))))))\n\
               (def again (fn (i acc) (if (eq i 0) acc \
                 (again (- i 1) (match (catch-fault (fn () (deep 10000))) ((Ok n) acc) ((Err p) (+ acc 1)))))))\n\
               (def run (fn () (let ((u (println (show (catch-fault (fn () (deep 10000)))))) \
                 (v (println (show (catch-fault (fn () (deep 100))))))) \
                 (println (show (again 20 0))))))\n";
    let want = "(Err (Pair \"eval.panic\" \"bottom\"))\n(Err (Pair \"eval.panic\" \"bottom\"))\n20";
    same_output(&format!("{defs}(def main (fn () (run)))"), want);
    // The same in a spawned task, whose body stacks are task-size.
    same_output(
        &format!("{defs}(def main (fn () (scope (fn (s) (await (spawn (fn () (run)) s))))))"),
        want,
    );
}

#[test]
fn catch_and_within_nest_with_handlers_and_scopes_in_a_loop() {
    if !have_clang() {
        return;
    }
    // Many catch points in a loop, in tasks: the body fibers are reused, the deadlines armed and
    // disarmed, and nothing leaks.
    let src = format!(
        "{ASK}(def one (fn (i) (match (catch-fault (fn () (match (within (if (eq (% i 3) 0) 0 10000) (fn () \
           (handle (if (eq (% i 5) 0) (panic \"p\") (let ((u (yield unit))) (ask))) (ask (k) (k i))))) \
           ((Some v) v) ((None) 0)))) ((Ok v) v) ((Err p) -1))))\n\
         (def go (fn (i acc) (if (eq i 0) acc (go (- i 1) (+ acc (one i))))))\n\
         (def main (fn () (println (show (scope (fn (s) (let ((a (spawn (fn () (go 300 0)) s)) \
           (b (spawn (fn () (go 300 0)) s))) (+ (await a) (await b)))))))))"
    );
    let c = codebase(&src);
    let want = interp(&c).unwrap();
    let b = build_main(&c);
    for threads in [1, 2, 8] {
        for _ in 0..3 {
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            assert_eq!(
                (r.stdout.as_str(), r.stderr.as_str(), r.code),
                (want.as_str(), "", 0),
                "{threads}"
            );
        }
    }
}

/// A scope in a suspended continuation whose task faults doesn't interrupt its owner, which runs
/// on; once resumed, the body unwinds to the scope at its next yield point, and the scope's fault
/// is caught around the resumption.
#[test]
fn a_faulted_scope_in_a_suspended_continuation_leaves_its_owner_running() {
    if !have_clang() {
        return;
    }
    let src = "(effect Ask (ask : (-> Int)))\n\
        (data (Kw e) (Kw (-> Int (! e (Kw e)))) (Fin Int))\n\
        (def main (fn () (let ((g (handle (scope (fn (s) (let ((c (spawn (fn () (let ((u (sleep 10))) \
          (panic \"c\"))) s)) (a (ask)) (u (yield unit))) a))) (ask (k) (Kw k)) (return (x) (Fin x)))) \
          (u (sleep 50)) (v (println \"alive\"))) \
          (println (show (catch-fault (fn () (match g ((Kw f) (match (f 7) ((Fin x) x) ((Kw h) -1))) \
          ((Fin x) x)))))))))";
    same_output(src, "alive\n(Err (Pair \"eval.panic\" \"c\"))");
}

/// A stack overflow is never caught: natively it ends the run (a guard-page signal), and the
/// interpreter's catch-fault passes it, so the run ends with it in both backends.
#[test]
fn a_stack_overflow_under_catch_fault_ends_the_run_in_both_backends() {
    if !have_clang() {
        return;
    }
    let m = faults_alike(
        // A String result: LLVM turns `(+ 1 (deep n))` into a constant-stack loop (P1 F4).
        "(def deep (fn (n) (string-length (string-append \"x\" (show (deep n))))))\n\
         (def main (fn () (println (show (match (catch-fault (fn () (deep 0))) \
           ((Ok n) \"ok\") ((Err (Pair c m)) c))))))",
        "eval.stack_overflow",
    );
    assert!(m.contains("the call stack overflowed"), "{m}");
}

/// A deadline as far off as an Int goes (2^62 - 1: Ints are 63-bit) saturates instead of
/// overflowing the clock.
#[test]
fn a_within_with_the_largest_deadline_completes() {
    check("within_huge");
}

/// A within that expires on a `recv` is handled on the timer thread, which pins the channel while
/// it takes the receiver off it. The task can unwind and retire before the timer drops that pin,
/// so the run must wait for the timer before the leak check, or the channel shows as leaked (or
/// is freed during it). ALANG_TEST_EXPIRE_PAUSE_MS (test-only) holds the timer thread before that
/// last drop, so a run that does not wait fails every time, not once in a while. Also run in a
/// loop of withins in tasks, unpaused.
#[test]
fn a_within_expiring_on_recv_is_waited_for_before_the_leak_check() {
    if !have_clang() {
        return;
    }
    let src = program("", "(within 20 (fn () (recv (chan 1))))");
    let c = codebase(&src);
    assert_eq!(interp(&c), Ok("(None)\n".to_string()), "interpreter");
    let b = build_main(&c);
    for threads in ["1", "8"] {
        let pause = [("ALANG_TEST_EXPIRE_PAUSE_MS", "300".to_string())];
        let r = run_with_args(&b.path, threads, &[], &pause, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            ("(None)\n", "", 0),
            "ALANG_THREADS={threads}"
        );
    }
    let looped = "(def one (fn (i) (match (within (% i 3) (fn () (recv (chan 1)))) \
                    ((None) 1) ((Some v) 0))))\n\
                  (def go (fn (i acc) (if (eq i 0) acc (go (- i 1) (+ acc (one i))))))\n\
                  (def main (fn () (println (show (scope (fn (s) (let ((a (spawn (fn () (go 200 0)) s)) \
                    (b (spawn (fn () (go 200 0)) s))) (+ (await a) (await b)))))))))";
    same_output(looped, "400");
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

/// P1 F3: an inline `/` whose divisor is zero at run time faults through the site's landing
/// pad, which releases the frame's String: caught, with no leak under 1 and 8 workers.
#[test]
fn inline_division_by_zero_releases_the_frame() {
    if !have_clang() {
        return;
    }
    same_output(
        &program(
            "(def dz (fn (s n) (let ((k (/ 10 n))) (string-append s (show k)))))\n",
            "(catch-fault (fn () (dz \"x\" 0)))",
        ),
        "(Err (Pair \"eval.div_by_zero\" \"division by zero\"))",
    );
}
