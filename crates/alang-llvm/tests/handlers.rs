#![allow(clippy::result_large_err)]
//! V7 (H34): native effect handlers on body fibers, against the interpreter. Every run checks
//! leaks (ALANG_CHECK_LEAKS=1, support::run_with_env).

mod support;
use support::*;

const ASK: &str = "(effect Ask (ask : (-> Int)))\n";
/// A continuation in data (a row parameter): `Kk` resumes, `Done` is a finished body.
const KK: &str = "(data (Kk e) (Kk (-> Int (! e (Kk e)))) (Done Int))\n";
const STOP: &str = "(effect Stop (stop : (-> Unit)))\n\
    (def bump (fn (m) (with-mutex (fn (n) (let ((u (stop))) (Pair (+ n 1) unit))) m)))\n";
/// A suspended body that holds an open scope with a long-sleeping task.
const HELD: &str = "(def held (fn () (handle (scope (fn (s) (let ((t (spawn (fn () (sleep 1000)) s))) (ask)))) \
    (ask (k) (Kk k)) (return (x) (Done x)))))\n";

#[test]
fn a_native_handler_resumes() {
    if !have_clang() {
        return;
    }
    assert_eq!(
        agrees(&format!(
            "{ASK}(def main (fn () (println (show (handle (+ (ask) (ask)) (ask (k) (k 21)))))))"
        )),
        "42\n"
    );
}

#[test]
fn ten_million_tail_resumptive_performs_run_in_constant_native_stack() {
    if !have_clang() {
        return;
    }
    // In a spawned task (64 MiB stack) under one handler: growth on the handler side of even
    // one small frame per perform would overflow (C2), as the non-tail control `(+ 0 (k 1))`
    // shows. Also under 2 and 8 workers, where the task migrates between performs. The
    // interpreter runs the tail version in Task 14's test (handlers.rs), with a budget larger
    // than the default that `agrees` uses, so here only the native output is checked.
    let prog = |clause: &str| {
        let c = codebase(&format!(
            "{ASK}(def spin (fn (n acc) (if (<= n 0) acc (spin (- n 1) (+ acc (ask))))))\n\
             (def main (fn () (println (show (scope (fn (s) (await (spawn (fn () \
             (handle (spin 10000000 0) (ask (k) {clause}))) s))))))))"
        ));
        build_main(&c)
    };
    let b = prog("(k 1)");
    for threads in [1, 2, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            ("10000000\n", "", 0),
            "{threads}"
        );
    }
    let r = run_with_timeout(&prog("(+ 0 (k 1))").path, 1, &here(), LIMIT);
    assert!(
        r.stderr.starts_with("error[eval.stack_overflow]"),
        "the non-tail control: {}",
        r.stderr
    );
}

#[test]
fn a_task_parks_inside_a_handled_body_and_a_clause_and_resumes_elsewhere() {
    if !have_clang() {
        return;
    }
    // Each perform's clause sleeps (a park), and the body sleeps between performs: under 8
    // workers the task resumes on other threads, on its body fiber and its main fiber.
    assert_eq!(
        agrees(&format!(
            "{ASK}(def go (fn (n acc) (if (<= n 0) acc (let ((u (sleep 1))) (go (- n 1) (+ acc (ask)))))))\n\
                         (def main (fn () (println (show (scope (fn (s) (let ((ts (spawn (fn () (handle (go 50 0) (ask (k) (let ((u (sleep 1))) (k 1))))) s))) (await ts))))))))"
        )),
        "50\n"
    );
}

// The fault-parity table (Task 17, spec §7). One test per row; each wraps its body as
// `(def main (fn () (let ((x BODY)) unit)))`, or prints for the rows that agree. `faults_alike`
// runs the interpreter, then 1 and 8 workers, and asks for one stderr line (so the leak check,
// which runs before the fault is printed, found nothing); `agrees` runs 1, 2 and 8 workers,
// several times each, with the leak check and an empty stderr.

fn fault_row(prelude: &str, body: &str, code: &str) -> String {
    faults_alike(
        &format!("{prelude}(def main (fn () (let ((x {body})) unit)))"),
        code,
    )
}

#[test]
fn fault_row_1_a_second_resume() {
    if !have_clang() {
        return;
    }
    fault_row(
        ASK,
        "(handle (ask) (ask (k) (+ (k 1) (k 2))))",
        "eval.resumed_twice",
    );
    // The same with the second resume in tail position.
    fault_row(
        ASK,
        "(handle (ask) (ask (k) (let ((a (k 1))) (k 2))))",
        "eval.resumed_twice",
    );
}

#[test]
fn fault_row_2_resuming_a_running_continuation() {
    if !have_clang() {
        return;
    }
    // Task 14's `resuming_a_running_continuation_faults`: the inner body calls its own `k`.
    fault_row(
        ASK,
        "(handle (let ((r (ref (fn (x) x)))) (handle (let ((u (ask))) ((ref-get r) 0)) \
         (ask (k) (let ((u (ref-set! k r))) (k 1))))) (ask (k) (k 0)))",
        "eval.resumed_twice",
    );
}

#[test]
fn fault_row_3_a_fault_in_a_body_passes_through_its_handler() {
    if !have_clang() {
        return;
    }
    fault_row(ASK, "(handle (/ 1 0) (ask (k) (k 1)))", "eval.div_by_zero");
}

#[test]
fn fault_row_4_a_fault_in_a_clause_drops_the_body() {
    if !have_clang() {
        return;
    }
    let m = fault_row(
        ASK,
        "(handle (+ (ask) 1) (ask (k) (panic \"clause\")))",
        "eval.panic",
    );
    assert!(m.starts_with("error[eval.panic]: clause"), "{m}");
}

#[test]
fn fault_row_5_a_clause_may_not_yield_while_its_body_holds_a_mutex() {
    if !have_clang() {
        return;
    }
    fault_row(
        STOP,
        "(let ((m (mutex 0))) (handle (bump m) (stop (k) (let ((u (sleep 1))) (k unit)))))",
        "mutex.yield_while_locked",
    );
}

#[test]
fn fault_row_6_a_continuation_does_not_cross_to_a_spawned_task() {
    if !have_clang() {
        return;
    }
    fault_row(
        ASK,
        "(handle (ask) (ask (k) (scope (fn (s) (await (spawn (fn () (k 1)) s))))))",
        "task.not_sendable",
    );
}

#[test]
fn fault_row_7_a_continuation_is_not_sent() {
    if !have_clang() {
        return;
    }
    fault_row(
        ASK,
        "(handle (ask) (ask (k) (let ((c (chan 1)) (u (send k c))) 0)))",
        "task.not_sendable",
    );
}

#[test]
fn fault_row_8_unwind_drop_releases_a_held_mutex() {
    if !have_clang() {
        return;
    }
    let src =
        std::fs::read_to_string(here().join("../alang-interp/tests/corpus/handlers_mutex.alang"))
            .unwrap();
    assert_eq!(agrees(&src), "0 1\n");
}

/// A body that opens a scope holding a task which would print after ten minutes, then performs.
const SLEEPER: &str = "(scope (fn (s) (let ((t (spawn (fn () (let ((u (sleep 600000))) \
    (println \"late\"))) s))) (ask))))";

#[test]
fn fault_row_9_unwind_drop_cancels_an_open_scope() {
    if !have_clang() {
        return;
    }
    // The clause drops `k`: the drop drains the body's scope, cancelling the sleeper, so nothing
    // prints "late" (in the interpreter's virtual time it would) and nothing waits ten minutes
    // (natively the run would hit LIMIT).
    assert_eq!(
        agrees(&format!(
            "{ASK}(def main (fn () (let ((x (handle {SLEEPER} (ask (k) 7)))) (println (show x)))))"
        )),
        "7\n"
    );
}

#[test]
fn fault_row_10_a_drop_during_a_faults_unwind() {
    if !have_clang() {
        return;
    }
    // The clause keeps `k` in a Ref and panics: the unwind releases the Ref, and the drop that
    // follows cancels the body's scope. One stderr line: no leak, no "late".
    let m = fault_row(
        ASK,
        &format!("(handle {SLEEPER} (ask (k) (let ((r (ref k))) (panic \"clause\"))))"),
        "eval.panic",
    );
    assert!(m.starts_with("error[eval.panic]: clause"), "{m}");
    // The same with the body also inside a with-mutex callback, under the scope: the drop
    // unwinds the callback (releasing the lock) before it drains the scope.
    let m = fault_row(
        STOP,
        "(let ((m (mutex 0))) (handle (scope (fn (s) (let ((t (spawn (fn () (let ((u (sleep 600000))) \
         (println \"late\"))) s))) (bump m)))) (stop (k) (let ((r (ref k))) (panic \"clause\")))))",
        "eval.panic",
    );
    assert!(m.starts_with("error[eval.panic]: clause"), "{m}");
}

/// The interpreter's handler corpus (Task 15), natively under 1, 2 and 8 workers, several runs
/// each, leak-checked (differential.rs runs it once under the default workers).
#[test]
fn the_handler_corpus_agrees_under_one_two_and_eight_workers() {
    if !have_clang() {
        return;
    }
    let dir = here().join("../alang-interp/tests/corpus");
    let mut paths: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| {
            p.extension().is_some_and(|e| e == "alang")
                && p.file_name()
                    .is_some_and(|n| n.to_string_lossy().starts_with("handlers_"))
        })
        .collect();
    paths.sort();
    for p in &paths {
        let want = std::fs::read_to_string(p.with_extension("out")).unwrap();
        assert_eq!(
            agrees(&std::fs::read_to_string(p).unwrap()),
            want,
            "{}",
            p.display()
        );
    }
    assert_eq!(paths.len(), 8);
}

/// The first perform call's effect operand (`invoke i64 @rt_perform(i32 F, i64 E, …)`) set to 99,
/// an effect no handler installs. Declarations spell `@rt_perform(i32,` with no space.
fn retarget_perform(ll: &str) -> String {
    let at = ll.find("@rt_perform(i32 ").expect("a perform call");
    let from = at + ll[at..].find(", i64 ").unwrap() + ", i64 ".len();
    let to = from + ll[from..].find(',').unwrap();
    format!("{}99{}", &ll[..from], &ll[to..])
}

#[test]
fn the_backstop_fires_on_an_edited_program() {
    if !have_clang() {
        return;
    }
    let c = codebase(&format!(
        "{ASK}(def main (fn () (let ((x (handle (ask) (ask (k) (k 1))))) unit)))"
    ));
    let b = build_main_edited(&c, retarget_perform);
    let r = run_with_timeout(&b.path, 1, &here(), LIMIT);
    assert!(
        r.stderr.starts_with("error[eval.unhandled_effect]"),
        "{}",
        r.stderr
    );
}

#[test]
fn a_resume_through_a_primitives_callback_is_blamed_on_its_caller() {
    if !have_clang() {
        return;
    }
    // with-mutex calls k (already resumed) from C: blamed on main, as in the interpreter, not on
    // `expr` (Task 16 review).
    let m = faults_alike(
        &format!(
            "{ASK}(def main (fn () (let ((m (mutex 0)) (x (handle (let ((y (ask))) (Pair y y)) \
             (ask (k) (let ((a (k 1)) (b (with-mutex k m))) a))))) unit)))"
        ),
        "eval.resumed_twice",
    );
    assert!(m.ends_with("(in `main`)\n"), "{m}");
}

#[test]
fn a_dropped_body_releases_its_mutex_before_the_next_with_mutex() {
    if !have_clang() {
        return;
    }
    // The drop runs at with-mutex's yield point, before its lock check (Q2); the contents are
    // unchanged (R6), and a resumed body stores its value.
    assert_eq!(
        agrees(&format!(
            "{STOP}(def main (fn () (let ((m (mutex 0)) (a (handle (bump m) (stop (k) unit))) \
             (b (with-mutex (fn (n) (Pair n n)) m)) (c (handle (bump m) (stop (k) (k unit)))) \
             (d (with-mutex (fn (n) (Pair n n)) m))) (println (show (+ (* b 10) d))))))"
        )),
        "1\n"
    );
}

#[test]
fn cancelling_a_task_unwinds_its_suspended_continuation() {
    if !have_clang() {
        return;
    }
    assert_eq!(
        agrees(&format!(
            "{ASK}(def worker (fn (c) (handle (+ (ask) 1) (ask (k) (match (recv c) ((None) 0) ((Some v) (k v)))))))\n\
             (def main (fn () (let ((c (the (Chan Int) (chan 0))) \
             (u (scope (fn (s) (let ((t (spawn (fn () (worker c)) s)) (y (sleep 20)) (v (cancel t))) unit))))) \
             (println \"7\"))))"
        )),
        "7\n"
    );
}

#[test]
fn a_drop_that_would_park_under_a_held_mutex_faults() {
    if !have_clang() {
        return;
    }
    // r's continuation holds an open scope; its last reference goes inside a with-mutex
    // callback, and the drop runs at the inner `handle`: draining that scope would park (C3).
    faults_alike(
        &format!(
            "{ASK}{KK}{HELD}(def main (fn () (let ((m (mutex 0)) (r (ref (held))) \
             (x (with-mutex (fn (n) (let ((u (ref-set! (Done 0) r))) (Pair n (handle 1 (ask (k) (k 1)))))) m))) unit)))"
        ),
        "mutex.yield_while_locked",
    );
}

#[test]
fn a_drop_queued_at_a_tasks_end_runs_in_that_task() {
    if !have_clang() {
        return;
    }
    // The task's result holds a continuation (not sendable, so it is released at the task's
    // end) whose body holds a mutex: its drop unwinds in the task, not in main (I1).
    faults_alike(
        &format!(
            "{ASK}{KK}(def main (fn () (let ((x (scope (fn (s) (let ((m (mutex 0))) (await (spawn (fn () (handle (with-mutex (fn (n) (let ((u (ask))) (Pair n (Done n)))) \
             m) (ask (k) (Kk k)))) s))))))) unit)))"
        ),
        "task.not_sendable",
    );
}

#[test]
fn a_continuation_resumed_by_another_task_faults() {
    if !have_clang() {
        return;
    }
    // g's initializer runs in a spawned task, which faults reading it (C3 A7); main reads g
    // after waiting for that initializer, and resuming it faults.
    let m = faults_alike(
        &format!(
            "{ASK}{KK}(def g (let ((u (sleep 5))) (handle (+ (ask) 1) (ask (k) (Kk k)) (return (x) (Done x)))))\n\
             (def main (fn () (let ((x (scope (fn (s) (let ((t (spawn (fn () (match g ((Kk f) 0) ((Done x) x))) s)) (y (sleep 1))) \
             (match g ((Kk f) (match (f 1) ((Kk h) 0) ((Done x) x))) ((Done x) x))))))) unit)))"
        ),
        "task.not_sendable",
    );
    assert!(
        m.contains("belongs to the task") || m.contains("`g` holds a Ref"),
        "{m}"
    );
}

#[test]
fn continuations_left_at_the_end_are_released() {
    if !have_clang() {
        return;
    }
    // The leak check is the assertion: in a global, in a dropped value, and after an unwound
    // fault.
    let src =
        format!("{ASK}{KK}(def g (handle (+ (ask) 1) (ask (k) (Kk k)) (return (x) (Done x))))\n");
    assert_eq!(
        agrees(&format!(
            "{src}(def main (fn () (let ((a (handle (+ (ask) 1) (ask (k) (Kk k)) (return (x) (Done x))))) \
             (println (show (match g ((Kk f) 1) ((Done x) x)))))))"
        )),
        "1\n"
    );
    faults_alike(
        &format!(
            "{src}(def main (fn () (let ((x (match g ((Kk f) (/ 1 0)) ((Done x) x)))) unit)))"
        ),
        "eval.div_by_zero",
    );
}

#[test]
fn the_entry_waits_for_tasks_a_suspended_scope_holds() {
    if !have_clang() {
        return;
    }
    assert_eq!(
        agrees(&format!(
            "{ASK}{KK}{HELD}(def main (fn () (println (show (match (held) ((Kk f) 1) ((Done x) x))))))"
        )),
        "1\n"
    );
}

/// `stash` captures a continuation in the task that runs it and leaves it in a Ref.
const STASH: &str = "(def body (fn () (+ (ask) 1)))\n\
    (def stash (fn (r) (handle (body) (ask (k) (let ((u (ref-set! (Kk k) r))) (Done 0))) \
    (return (x) (Done x)))))\n\
    (def g (let ((w (sleep 5)) (r (ref (Done 0))) (a (stash r))) r))\n";

#[test]
fn a_continuation_whose_task_has_ended_is_abandoned_when_dropped() {
    if !have_clang() {
        return;
    }
    // g's initializer runs in the spawned task, so that task owns the continuation g holds.
    // Main overwrites g's contents, dropping the last reference: the drop goes to the owner
    // while it runs, or is abandoned in place once it has ended (H29). Either way the spawned
    // task's fault is the outcome and the leak check finds nothing.
    let m = faults_alike(
        &format!(
            "{ASK}{KK}{STASH}(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn (fn () (let ((x g)) 0)) s)) (y (sleep 1)) \
             (u (ref-set! (Done 1) g))) 0))))) unit)))"
        ),
        "task.not_sendable",
    );
    assert!(m.contains("`g` holds a Ref"), "{m}");
}

#[test]
fn an_abandoned_continuation_gives_back_its_mutex() {
    if !have_clang() {
        return;
    }
    // As above, but the abandoned segment is inside a with-mutex callback on mm: main can take
    // mm afterwards (it is released, not left held), or is cancelled by the scope's fault.
    let m = faults_alike(
        &format!(
            "{ASK}{KK}(def mm (mutex 0))\n\
             (def bodym (fn () (with-mutex (fn (n) (let ((u (ask))) (Pair (+ n 1) unit))) mm)))\n\
             (def stash (fn (r) (handle (bodym) (ask (k) (let ((u (ref-set! (Kk k) r))) (Done 0))) \
             (return (x) (Done 0)))))\n\
             (def g (let ((w (sleep 5)) (r (ref (Done 0))) (a (stash r))) r))\n\
             (def main (fn () (let ((x (scope (fn (s) (let ((t (spawn (fn () (let ((x g)) 0)) s)) (y (sleep 1)) \
             (u (ref-set! (Done 1) g))) (with-mutex (fn (n) (Pair n n)) mm)))))) unit)))"
        ),
        "task.not_sendable",
    );
    assert!(m.contains("`g` holds a Ref"), "{m}");
}

#[test]
fn an_unwinding_tasks_drain_wakes_a_child_blocked_on_a_suspended_lock() {
    if !have_clang() {
        return;
    }
    // The clause holds m through its suspended body (lock_depth 1), spawns a child that blocks
    // natively on m, spins a little and faults. The unwind drains the scope with the lock still
    // held by the suspended body: the child's cancellation must wake it from its mutex wait, or
    // the drain deadlocks (H31). The body is dropped at the task's end, releasing m.
    faults_alike(
        &format!(
            "{STOP}(def spin (fn (n) (if (<= n 0) 0 (spin (- n 1)))))\n\
             (def main (fn () (let ((m (mutex 0)) \
             (x (scope (fn (s) (handle (bump m) (stop (k) (let ((t (spawn (fn () (with-mutex (fn (n) (Pair n n)) m)) s)) \
             (w (spin 300000)) (z (/ 1 0))) unit))))))) unit)))"
        ),
        "eval.div_by_zero",
    );
}

#[test]
fn a_scope_runs_its_bodys_drops_before_it_waits() {
    if !have_clang() {
        return;
    }
    // The clause drops the body, which holds m, and spawns a task that takes m. A native mutex
    // stays held until the drop runs, so the scope's wait for its tasks is a drop point: without
    // it the task waits for m forever (the interpreter's with-mutex never blocks).
    assert_eq!(
        agrees(&format!(
            "{STOP}(def main (fn () (let ((m (mutex 0)) (x (scope (fn (s) (handle (bump m) (stop (k) \
             (let ((t (spawn (fn () (with-mutex (fn (n) (Pair n n)) m)) s))) unit))))))) \
             (println (show (with-mutex (fn (n) (Pair n n)) m))))))"
        )),
        "0\n"
    );
}

#[test]
fn a_scopes_drop_point_cancels_a_dropped_bodys_tasks_in_both_backends() {
    if !have_clang() {
        return;
    }
    // The outer scope's body drops `held`'s continuation, whose open scope has a task that
    // prints after 10 ms. Both backends run that drop before the outer scope waits (H29), so the
    // task is cancelled before it prints (Task 16 review).
    assert_eq!(
        agrees(&format!(
            "{ASK}{KK}(def held (fn () (handle (scope (fn (s) (let ((t (spawn (fn () (let ((u (sleep 10))) \
             (println \"inner ran\"))) s))) (ask)))) (ask (k) (Kk k)) (return (x) (Done x)))))\n\
             (def main (fn () (let ((v (scope (fn (s) (let ((t (spawn (fn () (sleep 50)) s)) \
             (a (match (held) ((Kk f) 1) ((Done x) x)))) a))))) (println \"end\"))))"
        )),
        "end\n"
    );
}

#[test]
fn main_holds_two_hundred_thousand_suspended_bodies() {
    if !have_clang() {
        return;
    }
    // Only one root-size body stack is out at a time; the rest are task-size, so suspended
    // generators in main don't run out of address space (Task 16 review). Native only: the
    // interpreter's default step budget is too small for 200,000 of them.
    let c = codebase(&format!(
        "{ASK}{KK}(data (L a) (Nil) (Cons a (L a)))\n\
         (def one (fn () (handle (+ (ask) 1) (ask (k) (Kk k)) (return (x) (Done x)))))\n\
         (def mk (fn (n acc) (if (<= n 0) acc (mk (- n 1) (Cons (one) acc)))))\n\
         (def finish (fn (xs acc) (match xs ((Nil) acc) ((Cons g r) (finish r (+ acc (match g \
         ((Kk f) (match (f 1) ((Done x) x) ((Kk h) 0))) ((Done x) x))))))))\n\
         (def main (fn () (println (show (finish (mk 200000 (Nil)) 0)))))"
    ));
    let r = run_with_timeout(&build_main(&c).path, 1, &here(), LIMIT);
    assert_eq!(
        (r.stdout.as_str(), r.stderr.as_str(), r.code),
        ("400000\n", "", 0)
    );
}

#[test]
fn recursion_in_a_body_goes_as_deep_as_outside_it() {
    if !have_clang() {
        return;
    }
    // Eight million frames only just fit in main's 1 GiB, and a sanitized build's frames are
    // bigger, so under ALANG_SANITIZE the first run would overflow too. Not a sanitizer test
    // (sanitizer_skip would fail it under ALANG_REQUIRE_SANITIZERS), so a plain skip.
    if std::env::var_os("ALANG_SANITIZE").is_some() {
        eprintln!("warning: ALANG_SANITIZE is set; skipping the 8M-frame recursion test");
        return;
    }
    // A body in the root task gets a root-size stack, and one in a spawned task a task-size one
    // (I4): eight million frames fit in main's (1 GiB), not in a task's (64 MiB, at least 16
    // bytes a frame). Native only: the interpreter's frame limit is a million.
    // The `ref` keeps LLVM from turning `(+ 1 (deep …))` into a constant-stack loop (P1 F4).
    let deep =
        format!("{ASK}(def deep (fn (n) (if (<= n 0) 0 (+ 1 (ref-get (ref (deep (- n 1))))))))\n");
    let c = codebase(&format!(
        "{deep}(def main (fn () (println (show (handle (+ (ask) (deep 8000000)) (ask (k) (k 1)))))))"
    ));
    let r = run_with_timeout(&build_main(&c).path, 2, &here(), LIMIT);
    assert_eq!(
        (r.stdout.as_str(), r.stderr.as_str(), r.code),
        ("8000001\n", "", 0)
    );
    let c = codebase(&format!(
        "{deep}(def main (fn () (println (show (scope (fn (s) (await (spawn (fn () \
         (handle (+ (ask) (deep 8000000)) (ask (k) (k 1)))) s))))))))"
    ));
    let r = run_with_timeout(&build_main(&c).path, 2, &here(), LIMIT);
    assert!(
        r.stderr.starts_with("error[eval.stack_overflow]"),
        "{}",
        r.stderr
    );
}

#[test]
fn deep_and_nested_handlers_agree() {
    if !have_clang() {
        return;
    }
    // A perform skips an inner handler of another effect, and each resumption re-attaches the
    // whole chain.
    assert_eq!(
        agrees(&format!(
            "{ASK}(effect Tell (tell : (-> Int Unit)))\n\
             (def main (fn () (println (show (handle (handle (+ (ask) (let ((u (tell 5))) (ask))) \
             (tell (n k) (+ n (k unit)))) (ask (k) (k 100)))))))"
        )),
        "205\n"
    );
}

#[test]
fn handlers_run_clean_under_thread_sanitizer() {
    // Parks inside a body and inside a clause under 8 workers (I6). The build alone compiles the
    // runtime's TSan fiber annotations for body fibers, wherever clang can build with TSan; the
    // run is skipped where a trivial TSan binary doesn't run (macOS 26, plan amendment A13).
    if !have_clang() || !sanitizer_works("thread", false) {
        sanitizer_skip("clang cannot build with ThreadSanitizer");
        return;
    }
    let src = format!(
        "{ASK}(def go (fn (n acc) (if (<= n 0) acc (let ((u (sleep 1))) (go (- n 1) (+ acc (ask)))))))\n\
         (def main (fn () (println (show (scope (fn (s) (let ((ts (spawn (fn () (handle (go 20 0) (ask (k) (let ((u (sleep 1))) (k 1))))) s))) (await ts))))))))"
    );
    let b = build_sanitized(&codebase(&src), "thread");
    if !sanitizer_works("thread", true) {
        sanitizer_skip("ThreadSanitizer does not run here");
        return;
    }
    let r = run_with_timeout(&b.path, 8, &here(), LIMIT);
    assert_eq!((r.stdout.as_str(), r.code), ("20\n", 0), "{}", r.stderr);
    assert!(!r.stderr.contains("ThreadSanitizer"), "{}", r.stderr);
}

/// Whether a trivial program builds with `-fsanitize=kind` and, when `run`, runs (see stress.rs).
fn sanitizer_works(kind: &str, run: bool) -> bool {
    let Some(clang) = alang_llvm::find_clang() else {
        return false;
    };
    let dir = tempfile::Builder::new()
        .prefix(&format!("alang-hsan-{kind}-"))
        .tempdir()
        .unwrap();
    let src = dir.path().join("probe.c");
    let exe = dir.path().join("probe");
    let within = |cmd: &mut std::process::Command| -> bool {
        let Ok(mut child) = cmd
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()
        else {
            return false;
        };
        let start = std::time::Instant::now();
        loop {
            match child.try_wait() {
                Ok(Some(s)) => return s.success(),
                Ok(None) if start.elapsed() < std::time::Duration::from_secs(10) => {
                    std::thread::sleep(std::time::Duration::from_millis(20))
                }
                _ => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return false;
                }
            }
        }
    };
    std::fs::write(&src, "int main(void) { return 0; }\n").is_ok()
        && within(
            std::process::Command::new(clang)
                .arg(format!("-fsanitize={kind}"))
                .arg(&src)
                .arg("-o")
                .arg(&exe),
        )
        && (!run || within(&mut std::process::Command::new(&exe)))
}
