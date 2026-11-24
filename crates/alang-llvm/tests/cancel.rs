#![allow(clippy::result_large_err)]
//! C4: native unwinding, cancellation, fault propagation, timeout and race, against the
//! interpreter. Every run checks leaks (ALANG_CHECK_LEAKS=1, support::run_with_env).

mod support;
use support::*;

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

/// Faults in main unwind every frame; the heap is empty afterwards (the leak check runs).
#[test]
fn root_faults_unwind_and_leak_nothing() {
    if !have_clang() {
        return;
    }
    let m = faults_alike(
        &format!(
            "{LIST}(def g (fn (n xs) (if (<= n 0) (panic (string-append \"b\" \"oom\")) (Cons (show n) (g (- n 1) (Cons \"x\" xs))))))\n\
             (def main (fn () (let ((s \"keep\") (l (g 50 (Nil)))) (println s))))"
        ),
        "eval.panic",
    );
    assert_eq!(m, "error[eval.panic]: boom (in `g`)\n");
    // A fault inside a with-mutex callback unwinds through the runtime frame (no leak).
    faults_alike(
        "(def main (fn () (let ((m (mutex \"a\")) (x (with-mutex m (fn (s) (Pair s (/ 1 0)))))) unit)))",
        "eval.div_by_zero",
    );
    // A CAF whose initializer faults.
    faults_alike(
        "(def g (string-append \"a\" (panic \"init\")))\n(def main (fn () (let ((x g)) unit)))",
        "eval.panic",
    );
    // A fault in a scope's body waits for its (uncancelled) children, then reports.
    faults_alike(
        "(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn s (fn () (string-append \"a\" \"b\"))))) (panic \"body\")))))) unit)))",
        "eval.panic",
    );
}

/// Faults raised by C helpers with the mutex held or after the callback returned release it.
#[test]
fn runtime_frames_release_what_they_hold() {
    if !have_clang() {
        return;
    }
    // The lock rule faults inside the callback: lock_depth and the mutex are released.
    faults_alike(
        "(def main (fn () (let ((m (mutex 0)) (x (with-mutex m (fn (n) (Pair n (sleep 1)))))) unit)))",
        "mutex.yield_while_locked",
    );
    // The new contents aren't sendable: the pair's parts are released before the fault.
    faults_alike(
        "(def main (fn () (let ((m (mutex (fn (u) 0))) (x (with-mutex m (fn (g) (let ((r (ref 5))) (Pair (fn (u) (ref-get r)) \"out\")))))) unit)))",
        "task.not_sendable",
    );
    // A spawn whose thunk isn't sendable leaves the scope with nothing pending.
    faults_alike(
        "(def main (fn () (let ((r (ref 1)) (x (scope (fn (s) (spawn s (fn () (ref-get r))))))) unit)))",
        "task.not_sendable",
    );
    // An unwound with-mutex releases the mutex: the child the scope waits for can take it.
    faults_alike(
        "(def main (fn () (let ((m (mutex 0)) (x (scope (fn (s) (let ((t (spawn s (fn () (let ((u (sleep 20))) \
           (with-mutex m (fn (n) (Pair n n)))))))) (with-mutex m (fn (n) (Pair n (/ 1 n))))))))) unit)))",
        "eval.div_by_zero",
    );
    // An unwound initializer leaves its global uncomputed and wakes its waiters, which retry.
    faults_alike(
        "(def g (let ((u (sleep 50))) (+ 1 (panic \"init\"))))\n\
         (def main (fn () (let ((x (scope (fn (s) (let ((t (spawn s (fn () (let ((u (sleep 10))) g))))) g))))) unit)))",
        "eval.panic",
    );
}

/// `ll` without the `rt_dec` calls in its landing pads, and how many it removed.
fn strip_pad_decs(ll: &str) -> (String, usize) {
    let (mut out, mut removed, mut in_pad) = (String::new(), 0, false);
    for line in ll.lines() {
        let t = line.trim_start();
        if line.starts_with("lp") && line.ends_with(':') {
            in_pad = true;
        } else if t.starts_with("resume ") {
            in_pad = false;
        } else if in_pad && t.starts_with("call void @rt_dec(") {
            removed += 1;
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    (out, removed)
}

/// The leak check really runs after main faults: with the landing pads' decs removed from the IR,
/// the unwound frames leak, and that is reported instead of the fault.
#[test]
fn leaks_after_a_root_fault_are_reported() {
    if !have_clang() {
        return;
    }
    let c = codebase(&format!(
        "{LIST}(def g (fn (n xs) (if (<= n 0) (panic \"boom\") (Cons (show n) (g (- n 1) (Cons \"x\" xs))))))\n\
         (def main (fn () (let ((l (g 20 (Nil)))) unit)))"
    ));
    let removed = std::cell::Cell::new(0);
    let b = build_main_edited(&c, |ll| {
        let (out, n) = strip_pad_decs(ll);
        removed.set(n);
        out
    });
    assert!(removed.get() > 0, "no landing pad decs anything");
    for threads in [1, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(r.code, 101, "{}", r.stderr);
        assert!(
            r.stderr.starts_with("error[internal]: ") && r.stderr.ends_with(" objects leaked\n"),
            "{}",
            r.stderr
        );
    }
}

/// The interpreter's `cancel` tests (C2 Task 10), natively.
#[test]
fn cancel() {
    if !have_clang() {
        return;
    }
    faults_alike(
        "(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn s (fn () (let ((u (sleep 10000))) 5)))) (u (cancel t))) (await t)))))) unit)))",
        "task.cancelled",
    );
    // A task that never reaches a yield point completes anyway (R16).
    agrees(
        "(def main (fn () (println (show (scope (fn (s) (let ((t (spawn s (fn () 5))) (u (cancel t))) (await t))))))))",
    );
    // Cancelling a finished task does nothing.
    agrees(
        "(def main (fn () (println (show (scope (fn (s) (let ((t (spawn s (fn () 5))) (a (await t)) (u (cancel t))) (+ a (await t)))))))))",
    );
}

/// A cancelled task leaves whatever it waits on, and leaks nothing.
#[test]
fn cancelled_waiters_leave_their_queues() {
    if !have_clang() {
        return;
    }
    // Once the receiver is gone, a rendezvous send has nobody to hand to: deadlock.
    faults_alike(
        "(def main (fn () (let ((c (chan 0)) (u (scope (fn (s) (let ((t (spawn s (fn () (recv c)))) (y (sleep 20)) (v (cancel t))) unit)))) (w (send c 1))) unit)))",
        "deadlock",
    );
    // The receiver leaves as it is cancelled, not when it next runs: the canceller's own send
    // right after can't count on it.
    faults_alike(
        "(def main (fn () (let ((c (chan 0)) (u (scope (fn (s) (let ((t (spawn s (fn () (recv c)))) (y (sleep 20)) (v (cancel t))) (send c 1)))))) unit)))",
        "deadlock",
    );
    for wait in [
        "(sleep 100000)",
        "(recv c)",
        "(send c (Cons \"x\" (Nil)))",
        "(with-mutex m (fn (v) (Pair v unit)))",
        "(await (spawn s2 (fn () (recv c))))",
        // The body returns: the owner is cancelled in the scope's final wait, and cancels its
        // child (else this deadlocks).
        "(spawn s2 (fn () (recv c)))",
    ] {
        // A mutex holder can't park (the lock rule), so the with-mutex case never blocks; it
        // checks that a task cancelled around it still ends cleanly.
        agrees(&format!(
            "{LIST}(def main (fn () (let ((c (the (Chan (List String)) (chan 0))) (m (mutex 0)) \
               (n (scope (fn (s) (let ((t (spawn s (fn () (scope (fn (s2) (let ((r {wait})) 1)))))) \
                 (y (sleep 20)) (v (cancel t))) 7))))) (println (show n)))))"
        ));
    }
}

/// A task waiting for another task's global is cancelled out of that wait; the global's own
/// computation goes on, and its value is still delivered to others.
#[test]
fn cancelling_a_task_waiting_on_a_global() {
    if !have_clang() {
        return;
    }
    let g = "(def g (let ((u (sleep 500))) (string-append \"g\" \"!\")))\n";
    let body = "(scope (fn (s) (let ((a (spawn s (fn () g))) (y (sleep 30)) (b (spawn s (fn () g))) \
                (z (sleep 30)) (v (cancel b)))";
    assert_eq!(
        agrees(&format!(
            "{g}(def main (fn () (println {body} (await a)))))))"
        )),
        "g!\n"
    );
    faults_alike(
        &format!("{g}(def main (fn () (let ((x {body} (await b)))))) unit)))"),
        "task.cancelled",
    );
}

/// R16: a task spawned into a cancelled scope starts cancelled. It unwinds at its first yield
/// point (no "late"), and one that never yields completes. Native only: the spawner must be busy
/// without yield points while the scope is cancelled, which needs a second worker. The
/// interpreter (and one worker) never preempt it, so there the cancel comes too late, and the
/// interpreter's step budget would end the spin anyway.
#[test]
fn tasks_spawned_into_a_cancelled_scope_start_cancelled() {
    if !have_clang() {
        return;
    }
    let src = "(def spin (fn (n) (if (<= n 0) 0 (spin (- n 1)))))\n\
        (def main (fn () (let ((n (scope (fn (s) (let ((t (spawn s (fn () (scope (fn (s2) \
          (let ((k (spawn s2 (fn () (let ((x (spin 100000000)) \
            (q (spawn s2 (fn () (println \"late\")))) (r (spawn s2 (fn () (+ x 1))))) unit))))) 1)))))) \
          (y (sleep 20)) (v (cancel t))) 7))))) (println (show n)))))";
    let b = build_main(&codebase(src));
    for threads in [2, 8] {
        for _ in 0..3 {
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            assert_eq!(
                (r.stdout.as_str(), r.stderr.as_str(), r.code),
                ("7\n", "", 0),
                "ALANG_THREADS={threads}"
            );
        }
    }
}
