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
