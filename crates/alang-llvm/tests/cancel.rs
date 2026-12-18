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
        "(def main (fn () (let ((m (mutex \"a\")) (x (with-mutex (fn (s) (Pair s (/ 1 0))) m))) unit)))",
        "eval.div_by_zero",
    );
    // A CAF whose initializer faults.
    faults_alike(
        "(def g (string-append \"a\" (panic \"init\")))\n(def main (fn () (let ((x g)) unit)))",
        "eval.panic",
    );
    // A fault in a scope's body waits for its (uncancelled) children, then reports.
    faults_alike(
        "(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn (fn () (string-append \"a\" \"b\")) s))) (panic \"body\")))))) unit)))",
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
        "(def main (fn () (let ((m (mutex 0)) (x (with-mutex (fn (n) (Pair n (sleep 1))) m))) unit)))",
        "mutex.yield_while_locked",
    );
    // The new contents aren't sendable: the pair's parts are released before the fault.
    faults_alike(
        "(def main (fn () (let ((m (mutex (fn (u) 0))) (x (with-mutex (fn (g) (let ((r (ref 5))) (Pair (fn (u) (ref-get r)) \"out\"))) m))) unit)))",
        "task.not_sendable",
    );
    // A spawn whose thunk isn't sendable leaves the scope with nothing pending.
    faults_alike(
        "(def main (fn () (let ((r (ref 1)) (x (scope (fn (s) (spawn (fn () (ref-get r)) s))))) unit)))",
        "task.not_sendable",
    );
    // An unwound with-mutex releases the mutex: the child the scope waits for can take it. The
    // fault is main's (the interpreter's message, without its hash): the child is cancelled
    // while the scope drains, and neither faults nor deadlocks.
    let m = faults_alike(
        "(def main (fn () (let ((m (mutex 0)) (x (scope (fn (s) (let ((t (spawn (fn () (let ((u (sleep 20))) \
           (with-mutex (fn (n) (Pair n n)) m))) s))) (with-mutex (fn (n) (Pair n (/ 1 n))) m)))))) unit)))",
        "eval.div_by_zero",
    );
    assert_eq!(m, "error[eval.div_by_zero]: division by zero (in `main`)\n");
    // An unwound initializer leaves its global uncomputed and wakes its waiters, which retry. The
    // child retrying it is cancelled as the scope drains: main's fault is the one reported.
    let m = faults_alike(
        "(def g (let ((u (sleep 500))) (+ 1 (panic \"init\"))))\n\
         (def main (fn () (let ((x (scope (fn (s) (let ((t (spawn (fn () (let ((u (sleep 200))) g)) s))) g))))) unit)))",
        "eval.panic",
    );
    assert_eq!(m, "error[eval.panic]: init (in `g`)\n");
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
        "(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn (fn () (let ((u (sleep 600000))) 5)) s)) (u (cancel t))) (await t)))))) unit)))",
        "task.cancelled",
    );
    // A task that never reaches a yield point completes anyway (R16).
    agrees(
        "(def main (fn () (println (show (scope (fn (s) (let ((t (spawn (fn () 5) s)) (u (cancel t))) (await t))))))))",
    );
    // Cancelling a finished task does nothing.
    agrees(
        "(def main (fn () (println (show (scope (fn (s) (let ((t (spawn (fn () 5) s)) (a (await t)) (u (cancel t))) (+ a (await t)))))))))",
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
        "(def main (fn () (let ((c (chan 0)) (u (scope (fn (s) (let ((t (spawn (fn () (recv c)) s)) (y (sleep 20)) (v (cancel t))) unit)))) (w (send 1 c))) unit)))",
        "deadlock",
    );
    // The receiver leaves as it is cancelled, not when it next runs: the canceller's own send
    // right after can't count on it.
    faults_alike(
        "(def main (fn () (let ((c (chan 0)) (u (scope (fn (s) (let ((t (spawn (fn () (recv c)) s)) (y (sleep 20)) (v (cancel t))) (send 1 c)))))) unit)))",
        "deadlock",
    );
    for wait in [
        "(sleep 600000)",
        "(recv c)",
        "(send (Cons \"x\" (Nil)) c)",
        "(with-mutex (fn (v) (Pair v unit)) m)",
        "(await (spawn (fn () (recv c)) s2))",
        // The body returns: the owner is cancelled in the scope's final wait, and cancels its
        // child (else this deadlocks).
        "(spawn (fn () (recv c)) s2)",
    ] {
        // A mutex holder can't park (the lock rule), so the with-mutex case never blocks; it
        // checks that a task cancelled around it still ends cleanly.
        agrees(&format!(
            "{LIST}(def main (fn () (let ((c (the (Chan (List String)) (chan 0))) (m (mutex 0)) \
               (n (scope (fn (s) (let ((t (spawn (fn () (scope (fn (s2) (let ((r {wait})) 1)))) s)) \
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
    let body = "(scope (fn (s) (let ((a (spawn (fn () g) s)) (y (sleep 30)) (b (spawn (fn () g) s)) \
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
///
/// The cancel is ordered by synchronization, not by a sleep: `k` hands main a value on a channel
/// after its last yield point, and main cancels `t` only once it has that value. What can't be
/// ordered is the end of the spin against `t` running its drain (which sets `s2` cancelled): a
/// task with no yield points left can observe nothing, and only a pool request would keep `s2`
/// open without yielding. So that one race rests on a wide margin: the spin takes about 2 s,
/// while `t` only has to be scheduled on the free worker once main parks.
#[test]
fn tasks_spawned_into_a_cancelled_scope_start_cancelled() {
    if !have_clang() {
        return;
    }
    // `hash` is a call to rt_p_hash, an external in runtime.c that LLVM sees only as an opaque
    // declaration, so it cannot fold the spin away or hoist the calls out of it. 60M of them
    // take about 2.5 s a run (measured P1, debug and release test builds, load ~20): far
    // under LIMIT, and long enough that the cancel lands while `k` is still spinning.
    let src = "(def spin (fn (n acc) (if (<= n 0) acc (spin (- n 1) (+ acc (hash n))))))\n\
        (def main (fn () (let ((c (the (Chan Int) (chan 0))) \
          (n (scope (fn (s) (let ((t (spawn (fn () (scope (fn (s2) \
            (let ((k (spawn (fn () (let ((y (send 1 c)) (x (spin 60000000 0)) \
              (q (spawn (fn () (println \"late\")) s2)) (r (spawn (fn () (+ x 1)) s2))) unit)) s2))) 1)))) s)) \
            (y (recv c)) (v (cancel t))) 7))))) (println (show n)))))";
    let b = build_main(&codebase(src));
    for threads in [2, 8] {
        for _ in 0..2 {
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            assert_eq!(
                (r.stdout.as_str(), r.stderr.as_str(), r.code),
                ("7\n", "", 0),
                "ALANG_THREADS={threads}"
            );
        }
    }
}

/// A fault message's task suffix and suppressed count: (site, more).
type Shape = (Option<String>, Option<usize>);

fn shape(msg: &str) -> Shape {
    let site = msg
        .split("(in a task spawned in `")
        .nth(1)
        .map(|r| r[..r.find('`').unwrap()].to_string());
    let more = msg
        .split("(and ")
        .nth(1)
        .map(|r| r[..r.find(' ').unwrap()].parse().unwrap());
    (site, more)
}

/// Native and interpreter agree on the fault code, its task suffix and its suppressed count
/// (interpreter under 20 seeds), and native stdout never has "late" or "after" in it. Returns the
/// shape they agree on.
fn fault_parity(src: &str, code: &str) -> Shape {
    let c = codebase(src);
    let mut want = None;
    for seed in 0..20 {
        let cfg = alang_interp::Config {
            seed,
            ..interp_config()
        };
        let d = alang_interp::eval(&c, "(main unit)", &cfg)
            .unwrap_err()
            .remove(0);
        assert_eq!(d.code, code, "seed {seed}: {src}");
        let s = shape(&d.message);
        assert!(
            want.is_none() || want.as_ref() == Some(&s),
            "seed {seed} differs: {src}"
        );
        want = Some(s);
    }
    let b = build_main(&c);
    for threads in [1, 2, 8] {
        for _ in 0..if threads == 1 { 2 } else { 5 } {
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            assert_eq!(r.code, 101, "{threads}: {}", r.stderr);
            assert!(
                r.stderr.starts_with(&format!("error[{code}]: ")),
                "{}",
                r.stderr
            );
            assert_eq!(Some(shape(&r.stderr)), want, "{threads}: {}", r.stderr);
            assert!(
                !r.stdout.contains("late") && !r.stdout.contains("after"),
                "{}",
                r.stdout
            );
        }
    }
    want.unwrap()
}

/// The interpreter's fault propagation tests (C2 Task 10), natively: a child's fault cancels its
/// siblings and the scope's owner, and the scope re-raises it, counting the others (R9).
#[test]
fn child_faults_fail_their_scope() {
    if !have_clang() {
        return;
    }
    fault_parity(
        "(def main (fn () (let ((x (scope (fn (s) (let ((t (spawn (fn () (panic \"boom\")) s))) 1))))) unit)))",
        "eval.panic",
    );
    // Siblings and the scope body are cancelled: neither prints.
    fault_parity(
        "(def main (fn () (let ((x (scope (fn (s) (let ((a (spawn (fn () (let ((u (sleep 600000))) (println \"late\"))) s)) \
           (b (spawn (fn () (panic \"boom\")) s))) (let ((u (sleep 200))) (println \"after\"))))))) unit)))",
        "eval.panic",
    );
    // Nested scopes.
    fault_parity(
        "(def main (fn () (let ((x (scope (fn (s) (await (spawn (fn () (scope (fn (t) (let ((x (spawn (fn () (/ 1 0)) t))) (sleep 5))))) s)))))) unit)))",
        "eval.div_by_zero",
    );
    // Two faults: one reported, one counted.
    assert_eq!(
        fault_parity(
            "(def main (fn () (let ((x (scope (fn (s) (let ((a (spawn (fn () (panic \"a\")) s)) (b (spawn (fn () (panic \"b\")) s))) unit))))) unit)))",
            "eval.panic",
        ),
        (Some("main".to_string()), Some(1))
    );
    // A sibling awaiting the faulted task is cancelled, not re-faulted (no extra count).
    fault_parity(
        "(def main (fn () (let ((x (scope (fn (s) (let ((a (spawn (fn () (let ((u (sleep 20))) (panic \"a\"))) s)) \
           (b (spawn (fn () (await a)) s))) unit))))) unit)))",
        "eval.panic",
    );
    // An awaiter in a nested group isn't cancelled by the first fault: it re-raises that fault,
    // which reaches the outer scope again through `b` and is not counted (fault_eq).
    for body in [
        "(await (spawn (fn () (await a)) t))",
        "(let ((g (spawn (fn () (await a)) t))) (sleep 600000))",
    ] {
        fault_parity(
            &format!(
                "(def main (fn () (let ((x (scope (fn (s) (let ((a (spawn (fn () (let ((u (sleep 20))) (panic \"a\"))) s)) \
                   (b (spawn (fn () (scope (fn (t) {body}))) s))) unit))))) unit)))"
            ),
            "eval.panic",
        );
    }
}

const SLOW: &str = "(def slow (fn (ms v) (let ((u (sleep ms))) v)))\n\
    (def noisy (fn (ms v) (let ((u (sleep ms)) (w (println \"late\"))) v)))\n";

/// `timeout` and `race` natively (C2 Task 11's semantics): a timeout's child that completes wins,
/// one still running at the deadline is cancelled; a race's first finisher wins and the other is
/// cancelled; a fault wins over both; a cancelled owner cancels its children.
#[test]
fn timeout_and_race() {
    if !have_clang() {
        return;
    }
    let show = |e: &str| format!("{SLOW}(def main (fn () (println (show {e}))))");
    assert_eq!(agrees(&show("(timeout 1000 (fn () 7))")), "(Some 7)\n");
    assert_eq!(
        agrees(&show("(timeout 5000 (fn () (slow 10 1)))")),
        "(Some 1)\n"
    );
    assert_eq!(
        agrees(&show("(timeout 10 (fn () (noisy 600000 1)))")),
        "(None)\n"
    );
    assert_eq!(
        agrees(&show("(timeout 0 (fn () (noisy 600000 1)))")),
        "(None)\n"
    );
    assert_eq!(
        agrees(&show("(race (fn () (slow 10 1)) (fn () (noisy 600000 2)))")),
        "(Left 1)\n"
    );
    assert_eq!(
        agrees(&show(
            "(race (fn () (noisy 600000 1)) (fn () (slow 10 \"b\")))"
        )),
        "(Right \"b\")\n"
    );
    // Nested: the inner timeout expires inside the outer one.
    assert_eq!(
        agrees(&show(
            "(timeout 5000 (fn () (timeout 10 (fn () (noisy 600000 1)))))"
        )),
        "(Some (None))\n"
    );
    fault_parity(
        &format!("{SLOW}(def main (fn () (let ((x (timeout 1000 (fn () (panic \"x\"))))) unit)))"),
        "eval.panic",
    );
    fault_parity(
        &format!(
            "{SLOW}(def main (fn () (let ((x (race (fn () (panic \"x\")) (fn () (slow 600000 2))))) unit)))"
        ),
        "eval.panic",
    );
    // Sendability is checked before anything starts: the first thunk never runs.
    let m = faults_alike(
        "(def main (fn () (let ((r (ref 1)) (x (timeout 10 (fn () (ref-get r))))) unit)))",
        "task.not_sendable",
    );
    assert!(m.contains("`timeout`'s thunk"), "{m}");
    let src = "(def main (fn () (let ((r (ref 1)) (x (race (fn () (println \"late\")) (fn () (ref-get r))))) unit)))";
    let m = faults_alike(src, "task.not_sendable");
    assert!(m.contains("`race`'s thunk"), "{m}");
    let b = build_main(&codebase(src));
    for threads in [1, 2, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!((r.stdout.as_str(), r.code), ("", 101), "{threads}");
    }
    // A timeout cancelled from outside cancels its child.
    fault_parity(
        &format!(
            "{SLOW}(def main (fn () (let ((x (scope (fn (s) (let ((a (spawn (fn () (timeout 5000 (fn () (noisy 600000 1)))) s)) \
               (b (spawn (fn () (let ((u (sleep 30))) (panic \"boom\"))) s))) unit))))) unit)))"
        ),
        "eval.panic",
    );
    // A race cancelled from outside, likewise.
    fault_parity(
        &format!(
            "{SLOW}(def main (fn () (let ((x (scope (fn (s) (let ((a (spawn (fn () (race (fn () (noisy 600000 1)) (fn () (noisy 600000 2)))) s)) \
               (b (spawn (fn () (let ((u (sleep 30))) (panic \"boom\"))) s))) unit))))) unit)))"
        ),
        "eval.panic",
    );
}

/// What build.unsupported used to refuse now builds: a primitive used as a value, and one in a
/// CAF's initializer.
#[test]
fn timeout_and_race_as_values_and_in_initializers() {
    if !have_clang() {
        return;
    }
    assert_eq!(
        agrees(
            "(def main (fn () (let ((f race)) (println (show (f (fn () 1) (fn () (sleep 600000))))))))"
        ),
        "(Left 1)\n"
    );
    assert_eq!(
        agrees("(def c (timeout 1000 (fn () 1)))\n(def main (fn () (println (show c))))"),
        "(Some 1)\n"
    );
}

/// Fault parity over more shapes of program (C4 plan, Task 6): each agrees with the interpreter
/// on code, task suffix and suppressed count, which must be the row's (site, more); prints nothing
/// after the fault, and leaks nothing.
#[test]
fn fault_parity_table() {
    if !have_clang() {
        return;
    }
    let late = "(println \"late\")";
    let table = [
        // Three scopes deep.
        (
            "(def main (fn () (let ((x (scope (fn (s1) (await (spawn (fn () (scope (fn (s2) (await (spawn (fn () \
               (scope (fn (s3) (await (spawn (fn () (panic \"deep\")) s3))))) s2))))) s1)))))) unit)))"
                .to_string(),
            "eval.panic",
            (Some("main"), None),
        ),
        // In a with-mutex callback inside a task.
        (
            "(def main (fn () (let ((m (mutex 0)) (x (scope (fn (s) (await (spawn (fn () \
               (with-mutex (fn (v) (Pair v (/ 1 v))) m)) s)))))) unit)))"
                .to_string(),
            "eval.div_by_zero",
            (Some("main"), None),
        ),
        // While siblings block in send, in recv, and on another task's global.
        (
            format!(
                "(def g (let ((u (sleep 600000))) 1))\n\
                 (def main (fn () (let ((c (the (Chan Int) (chan 0))) (d (the (Chan Int) (chan 0))) \
                   (x (scope (fn (s) (let ((a (spawn (fn () (let ((u (send 1 c))) {late})) s)) \
                     (b (spawn (fn () (let ((u (recv d))) {late})) s)) \
                     (e (spawn (fn () (let ((u g)) {late})) s)) \
                     (f (spawn (fn () (let ((u g)) {late})) s)) \
                     (h (spawn (fn () (let ((u (sleep 200))) (panic \"boom\"))) s))) unit))))) unit)))"
            ),
            "eval.panic",
            (Some("main"), None),
        ),
        // `cancel` of a task blocked in `await` of another blocked task: awaiting it faults.
        (
            format!(
                "(def main (fn () (let ((c (the (Chan Int) (chan 0))) \
                   (x (scope (fn (s) (let ((a (spawn (fn () (recv c)) s)) \
                     (b (spawn (fn () (let ((u (await a))) {late})) s)) \
                     (y (sleep 200)) (v (cancel b))) (await b)))))) unit)))"
            ),
            "task.cancelled",
            (None, None),
        ),
        // In a race child while the other child waits in a nested scope.
        (
            format!(
                "(def main (fn () (let ((x (race (fn () (let ((u (sleep 200))) (panic \"r\"))) \
                   (fn () (scope (fn (s) (await (spawn (fn () (let ((u (sleep 600000))) {late})) s)))))))) unit)))"
            ),
            "eval.panic",
            (Some("main"), None),
        ),
        // Two siblings fault in a nested scope while a third blocks in recv: one fault is
        // reported through both scopes, the other counted. Neither faulting task has a yield
        // point, so the first fault can't cancel the second before it is raised.
        (
            format!(
                "(def main (fn () (let ((c (the (Chan Int) (chan 0))) \
                   (x (scope (fn (s) (await (spawn (fn () (scope (fn (t) \
                     (let ((r (spawn (fn () (let ((u (recv c))) {late})) t)) \
                           (a (spawn (fn () (panic \"a\")) t)) \
                           (b (spawn (fn () (panic \"b\")) t))) \
                       (let ((u (sleep 200))) {late}))))) s)))))) unit)))"
            ),
            "eval.panic",
            (Some("main"), Some(1)),
        ),
    ];
    for (src, code, want) in &table {
        let (site, more) = want;
        assert_eq!(
            fault_parity(src, code),
            (site.map(str::to_string), *more),
            "{src}"
        );
    }
}

// V7 (Task 17): unwinding and cancellation with suspended continuations.

const ASK: &str = "(effect Ask (ask : (-> Int)))\n";
/// A continuation in data: `Kk` resumes, `Done` is a finished body.
const KK: &str = "(data (Kk e) (Kk (-> Int (! e (Kk e)))) (Done Int))\n";
/// A suspended body (`(+ (ask) 1)`, waiting in its `ask`).
const SUSPENDED: &str =
    "(def held (fn () (handle (+ (ask) 1) (ask (k) (Kk k)) (return (x) (Done x)))))\n";

/// As `root_faults_unwind_and_leak_nothing`, with a suspended continuation held by every frame
/// the fault unwinds: the unwind drops it, and the leak check finds nothing.
#[test]
fn root_faults_unwind_suspended_continuations_and_leak_nothing() {
    if !have_clang() {
        return;
    }
    let g = "(def g (fn (n c xs) (if (<= n 0) (panic (string-append \"b\" \"oom\")) \
             (Cons (show n) (g (- n 1) c (Cons \"x\" xs))))))\n";
    let m = faults_alike(
        &format!(
            "{LIST}{ASK}{KK}{SUSPENDED}{g}(def main (fn () (let ((s \"keep\") (l (g 50 (held) (Nil)))) (println s))))"
        ),
        "eval.panic",
    );
    assert_eq!(m, "error[eval.panic]: boom (in `g`)\n");
    // The same in a spawned task, whose fault fails the scope.
    faults_alike(
        &format!(
            "{LIST}{ASK}{KK}{SUSPENDED}{g}(def main (fn () (let ((x (scope (fn (s) (await (spawn (fn () (g 50 (held) (Nil))) s)))))) unit)))"
        ),
        "eval.panic",
    );
    // A fault inside a with-mutex callback while a suspended continuation is held in the frame
    // that called it.
    faults_alike(
        &format!(
            "{ASK}{KK}{SUSPENDED}(def main (fn () (let ((c (held)) (m (mutex \"a\")) \
             (x (with-mutex (fn (s) (Pair s (/ 1 0))) m))) unit)))"
        ),
        "eval.div_by_zero",
    );
}

/// A `timeout` whose thunk handles `Ask` itself and is cut off while its body is suspended: in
/// the clause's sleep, in a sleep inside the handled body, and with the continuation stashed in
/// a Ref while the clause sleeps (a Ref the clause closure doesn't capture: through one it
/// does, the record and the Ref form a cycle, which leaks natively as cycles do, H31). The
/// cancellation unwinds the body; nothing prints "late".
#[test]
fn a_timeout_cuts_off_a_suspended_handler() {
    if !have_clang() {
        return;
    }
    let show = |e: &str| format!("{ASK}{KK}{SLOW}(def main (fn () (println (show {e}))))");
    for thunk in [
        "(handle (+ (ask) 1) (ask (k) (let ((u (sleep 600000))) (k 1))))",
        "(handle (+ (ask) (noisy 600000 1)) (ask (k) (k 1)))",
        "(handle (+ (ask) 1) (ask (k) (let ((r (ref k)) (w (noisy 600000 1))) 0)))",
    ] {
        assert_eq!(
            agrees(&show(&format!("(timeout 10 (fn () {thunk}))"))),
            "(None)\n",
            "{thunk}"
        );
    }
    // One that finishes before the deadline wins.
    assert_eq!(
        agrees(&show(
            "(timeout 5000 (fn () (handle (+ (ask) 1) (ask (k) (let ((u (sleep 1))) (k 1))))))"
        )),
        "(Some 2)\n"
    );
}

/// A woken receiver that is cancelled before it takes the value passes its wake on, so the
/// other receiver gets the value instead of the run deadlocking (F2, wake_one).
#[test]
fn a_cancelled_receiver_passes_its_wake_on() {
    if !have_clang() {
        return;
    }
    let src = "(def main (fn () (let ((c (the (Chan Int) (chan 0))) \
        (r (scope (fn (s) (let ((a (spawn (fn () (recv c)) s)) (b (spawn (fn () (recv c)) s)) \
          (y (sleep 20)) (u (cancel a)) (v (send 5 c))) (await b)))))) (println (show r)))))";
    for _ in 0..5 {
        assert_eq!(agrees(src), "(Some 5)\n");
    }
}

/// The same for a woken sender: the room it was woken for goes to the next sender. Main awaits
/// `b` before its second recv, whose registration would otherwise wake `b` itself (R7).
#[test]
fn a_cancelled_sender_passes_its_wake_on() {
    if !have_clang() {
        return;
    }
    let src = "(def main (fn () (let ((c (the (Chan Int) (chan 1))) (u (send 0 c)) \
        (r (scope (fn (s) (let ((a (spawn (fn () (send 1 c)) s)) (b (spawn (fn () (send 2 c)) s)) \
          (y (sleep 20)) (v (cancel a)) (x (recv c)) (w (await b)) (z (recv c))) (Pair x z)))))) \
        (println (show r)))))";
    for _ in 0..5 {
        assert_eq!(agrees(src), "(Pair (Some 0) (Some 2))\n");
    }
}

/// A receiver whose `within` expires while it waits leaves the channel on the timer thread
/// (leave_channel) and passes on a wake it may have been given: the single send lands at about
/// the deadline, and exactly one of `a` and `b` gets it. If `a` got it, a second send lets `b`
/// finish; either way the run prints the same and never hangs with the value buffered and `b`
/// parked (F2, wake_one). The interpreter's virtual clock settles the race one way; natively it
/// is repeated under 8 workers.
#[test]
fn an_expiring_receiver_passes_its_wake_on() {
    if !have_clang() {
        return;
    }
    let src = "(def main (fn () (let ((c (the (Chan Int) (chan 0))) \
        (r (scope (fn (s) (let ((a (spawn (fn () (within 20 (fn () (recv c)))) s)) \
          (b (spawn (fn () (recv c)) s)) (y (sleep 20)) (v (send 5 c))) \
          (match (await a) ((Some x) (let ((u (send 6 c))) (Pair x (await b)))) \
            ((None) (Pair (await b) (Some 6))))))))) (println (show r)))))";
    let c = codebase(src);
    let want = interp(&c).unwrap_or_else(|code| panic!("interpreter faulted: {code}"));
    assert_eq!(want, "(Pair (Some 5) (Some 6))\n");
    let b = build_main(&c);
    for (threads, runs) in [(1, 3), (2, 5), (8, 20)] {
        for _ in 0..runs {
            let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
            assert_eq!(
                (r.stdout.as_str(), r.stderr.as_str(), r.code),
                (want.as_str(), "", 0),
                "ALANG_THREADS={threads}"
            );
        }
    }
}
