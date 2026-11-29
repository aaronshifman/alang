#![allow(clippy::result_large_err)]

use std::collections::BTreeSet;
use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;
use alang_syntax::Diagnostic;

pub const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
    (def spawn-all (fn (s f xs) (match xs ((Nil) (Nil)) ((Cons x t) (Cons (spawn (fn () (f x)) s) (spawn-all s f t))))))\n\
    (def await-all (fn (ts) (match ts ((Nil) (Nil)) ((Cons t r) (Cons (await t) (await-all r))))))\n\
    (def spawn-n (fn (s n f) (if (<= n 0) unit (let ((t (spawn f s))) (spawn-n s (- n 1) f)))))\n";

fn cfg(seed: u64) -> Config {
    Config {
        seed,
        max_steps: 50_000_000,
        timeout: Duration::from_secs(30),
        check_leaks: true,
        no_reuse: true,
        ..Config::default()
    }
}

fn codebase(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    }
    c
}

/// (value or `exit N`, stdout) on success, or the first diagnostic.
fn once(c: &Codebase, expr: &str, cfg: &Config) -> Result<(String, String), Diagnostic> {
    match eval(c, expr, cfg) {
        Ok(e) => Ok((
            match e.outcome {
                EvalOutcome::Value(v) => v,
                EvalOutcome::Exited(n) => format!("exit {n}"),
            },
            e.stdout,
        )),
        Err(mut ds) => Err(ds.remove(0)),
    }
}

/// Runs `expr` under 50 seeds, with leak checks; every run must give the same result.
pub fn all_seeds(defs: &str, expr: &str) -> Result<(String, String), Diagnostic> {
    let c = codebase(defs);
    let first = once(&c, expr, &cfg(0));
    for seed in 1..50 {
        assert_eq!(
            once(&c, expr, &cfg(seed)),
            first,
            "seed {seed} differs: {expr}"
        );
    }
    first
}

fn value(defs: &str, expr: &str) -> String {
    all_seeds(defs, expr)
        .unwrap_or_else(|d| panic!("{expr}: {d:#?}"))
        .0
}

fn fault(defs: &str, expr: &str) -> Diagnostic {
    match all_seeds(defs, expr) {
        Ok(v) => panic!("{expr}: expected a fault, got {v:?}"),
        Err(d) => d,
    }
}

#[test]
fn spawn_and_await() {
    assert_eq!(
        value(
            "",
            "(scope (fn (s) (let ((t (spawn (fn () (+ 20 22)) s))) (await t))))"
        ),
        "42"
    );
    assert_eq!(
        value(
            LIST,
            "(scope (fn (s) (await-all (spawn-all s (fn (x) (* x x)) (Cons 1 (Cons 2 (Cons 3 (Nil))))))))"
        ),
        "(Cons 1 (Cons 4 (Cons 9 (Nil))))"
    );
}

#[test]
fn a_scope_waits_for_tasks_nobody_awaits() {
    let r = all_seeds(
        LIST,
        "(scope (fn (s) (let ((u (spawn-n s 3 (fn () (println \"child\"))))) 7)))",
    )
    .unwrap();
    assert_eq!(r, ("7".into(), "child\nchild\nchild\n".into()));
}

#[test]
fn a_finished_task_can_be_awaited_after_its_scope() {
    assert_eq!(
        value(
            "",
            "(let ((t (scope (fn (s) (spawn (fn () 5) s))))) (await t))"
        ),
        "5"
    );
    assert_eq!(value("", "(scope (fn (s) (spawn (fn () 1) s)))"), "<task>");
}

#[test]
fn nested_scopes() {
    assert_eq!(
        value(
            "",
            "(scope (fn (s) (await (spawn (fn () (scope (fn (t) (+ 1 (await (spawn (fn () 1) t)))))) s))))"
        ),
        "2"
    );
}

#[test]
fn the_seed_chooses_the_interleaving() {
    let c = codebase(LIST);
    let expr = "(scope (fn (s) (let ((a (spawn (fn () (println \"a\")) s)) \
                (b (spawn (fn () (println \"b\")) s))) unit)))";
    let outs: BTreeSet<String> = (0..50)
        .map(|seed| once(&c, expr, &cfg(seed)).unwrap().1)
        .collect();
    assert_eq!(outs, ["a\nb\n".to_string(), "b\na\n".to_string()].into());
    assert_eq!(once(&c, expr, &cfg(7)), once(&c, expr, &cfg(7)));
}

#[test]
fn yield_lets_other_tasks_run() {
    let c = codebase("");
    let expr = "(scope (fn (s) (let ((t (spawn (fn () (println \"child\")) s)) \
                (y (yield)) (u (println \"parent\"))) unit)))";
    let outs: BTreeSet<String> = (0..50)
        .map(|seed| once(&c, expr, &cfg(seed)).unwrap().1)
        .collect();
    assert!(outs.contains("child\nparent\n"), "{outs:?}");
}

#[test]
fn spawning_into_a_finished_scope_faults() {
    let d = fault("", "(let ((s (scope (fn (s) s)))) (spawn (fn () 1) s))");
    assert_eq!(d.code, "scope.closed");
}

#[test]
fn values_holding_refs_cannot_cross() {
    let d = fault(
        "",
        "(let ((r (ref 0))) (scope (fn (s) (await (spawn (fn () (ref-get r)) s)))))",
    );
    assert_eq!(d.code, "task.not_sendable");
    let d = fault(
        "",
        "(scope (fn (s) (await (spawn (fn () (let ((r (ref 1))) (fn (u) (ref-get r)))) s))))",
    );
    assert_eq!(d.code, "task.not_sendable");
}

#[test]
fn too_many_tasks() {
    let c = codebase(LIST);
    let small = Config {
        max_tasks: 3,
        ..cfg(0)
    };
    let d = once(&c, "(scope (fn (s) (spawn-n s 5 (fn () unit))))", &small).unwrap_err();
    assert_eq!(d.code, "eval.too_many_tasks");
}

const PIPES: &str = "(def produce (fn (c i n) (if (>= i n) (close c) (let ((u (send i c))) (produce c (+ i 1) n)))))\n\
    (def total (fn (c acc) (match (recv c) ((None) acc) ((Some x) (total c (+ acc x))))))\n";

#[test]
fn channels_carry_values_in_order_and_close() {
    for cap in [0, 1, 4] {
        let expr = format!(
            "(let ((c (chan {cap}))) (scope (fn (s) (let ((p (spawn (fn () (produce c 0 10)) s))) (total c 0)))))"
        );
        assert_eq!(value(PIPES, &expr), "45", "capacity {cap}");
    }
    assert_eq!(
        value(
            "",
            "(let ((c (chan 2)) (u (send 1 c)) (v (close c)) (a (recv c))) (Pair a (recv c)))"
        ),
        "(Pair (Some 1) (None))"
    );
}

#[test]
fn channel_faults() {
    assert_eq!(fault("", "(chan -1)").code, "chan.bad_capacity");
    assert_eq!(
        fault("", "(let ((c (chan 1)) (u (close c))) (close c))").code,
        "chan.closed"
    );
    assert_eq!(
        fault("", "(let ((c (chan 1)) (u (close c))) (send 1 c))").code,
        "chan.closed"
    );
    let d = fault(
        "",
        "(let ((r (ref 1)) (c (chan 1))) (send (fn (u) (ref-get r)) c))",
    );
    assert_eq!(d.code, "task.not_sendable");
}

#[test]
fn deadlocks_are_reported() {
    let d = fault("", "(let ((c (chan 0))) (recv c))");
    assert_eq!(d.code, "deadlock");
    assert_eq!(
        d.message,
        "every task is blocked:\n  the main task waits for recv in `expr`"
    );
    let defs = "(def consume (fn (c) (recv c)))\n\
        (def go (fn () (let ((c (chan 0))) (scope (fn (s) (let ((t (spawn (fn () (consume c)) s))) (consume c)))))))";
    let d = fault(defs, "(go)");
    assert_eq!(
        d.message,
        "every task is blocked:\n  the main task waits for recv in `consume`\n  \
         a task spawned in `go` waits for recv in `consume`"
    );
    assert_eq!(
        fault("", "(let ((c (chan 1)) (u (send 1 c))) (send 2 c))").code,
        "deadlock"
    );
}

#[test]
fn channels_with_several_senders_and_receivers() {
    let defs = format!(
        "{PIPES}(def go (fn (cap) (let ((c (chan cap))) (scope (fn (s) (let ((p (spawn (fn () (produce c 0 20)) s)) (q (spawn (fn () (total c 0)) s))) (+ (total c 0) (await q))))))))"
    );
    for cap in [0, 2] {
        assert_eq!(
            value(&defs, &format!("(go {cap})")),
            "190",
            "two receivers, capacity {cap}"
        );
    }
    let defs = format!(
        "{PIPES}(def snd (fn (c i n) (if (>= i n) unit (let ((u (send i c))) (snd c (+ i 1) n)))))\n\
         (def take (fn (c k acc) (if (<= k 0) acc (match (recv c) ((None) acc) ((Some x) (take c (- k 1) (+ acc x)))))))\n\
         (def go2 (fn (cap) (let ((c (chan cap))) (scope (fn (s) (let ((p (spawn (fn () (snd c 0 10)) s)) (q (spawn (fn () (snd c 0 10)) s))) (take c 20 0)))))))"
    );
    for cap in [0, 1, 3] {
        assert_eq!(
            value(&defs, &format!("(go2 {cap})")),
            "90",
            "two senders, capacity {cap}"
        );
    }
}

#[test]
fn rendezvous_and_close_with_parked_tasks() {
    // A receiver already waiting when the send happens.
    let d = "(def go (fn () (let ((c (chan 0))) (scope (fn (s) (let ((r (spawn (fn () (recv c)) s)) (y (yield)) (y2 (yield)) (u (send 7 c))) (await r)))))))";
    assert_eq!(value(d, "(go)"), "(Some 7)");
    // Closing wakes every parked receiver.
    let d = "(def go (fn () (let ((c (chan 0))) (scope (fn (s) (let ((a (spawn (fn () (recv c)) s)) (b (spawn (fn () (recv c)) s)) (y (yield)) (z (yield)) (u (close c))) (Pair (await a) (await b))))))))";
    assert_eq!(value(d, "(go)"), "(Pair (None) (None))");
    // Two senders and no receiver.
    let d = "(def go (fn () (let ((c (chan 0))) (scope (fn (s) (let ((a (spawn (fn () (send 1 c)) s))) (send 2 c)))))))";
    assert_eq!(fault(d, "(go)").code, "deadlock");
}

#[test]
fn buffered_heap_values_are_released() {
    let d = "(data (Box a) (Box a))\n(def go (fn () (let ((c (chan 3)) (u (send (Box 1) c)) (v (send (Box 2) c))) (recv c))))";
    assert_eq!(value(d, "(go)"), "(Some (Box 1))");
}

#[test]
fn a_mutex_serializes_updates() {
    let expr = "(let ((m (mutex 0)) \
        (u (scope (fn (s) (spawn-n s 10 (fn () (with-mutex (fn (n) (Pair (+ n 1) unit)) m))))))) \
        (with-mutex (fn (n) (Pair n n)) m))";
    assert_eq!(value(LIST, expr), "10");
    // What the callback returns besides the new contents may hold anything.
    assert_eq!(
        value(
            "",
            "(let ((m (mutex 1))) (array-length (with-mutex (fn (n) (Pair n (array-new n 0))) m)))"
        ),
        "1"
    );
}

#[test]
fn a_mutex_callback_may_not_reach_a_yield_point() {
    for body in [
        "(Pair n (println \"x\"))",
        "(Pair n (yield))",
        "(Pair (with-mutex (fn (k) (Pair k k)) m) unit)",
        "(Pair n (scope (fn (s) unit)))",
    ] {
        let expr = format!("(let ((m (mutex 0))) (with-mutex (fn (n) {body}) m))");
        let d = fault("", &expr);
        assert_eq!(d.code, "mutex.yield_while_locked", "{body}");
    }
    assert!(
        fault(
            "",
            "(let ((m (mutex 0))) (with-mutex (fn (n) (Pair n (println \"x\"))) m))"
        )
        .message
        .contains("yield point")
    );
}

#[test]
fn mutex_contents_must_be_sendable_at_run_time() {
    let d = fault("", "(let ((r (ref 1))) (mutex (fn (u) (ref-get r))))");
    assert_eq!(d.code, "task.not_sendable");
    let d = fault(
        "",
        "(let ((m (mutex (fn (u) 0)))) (with-mutex (fn (g) (let ((r (ref 5))) (Pair (fn (u) (ref-get r)) unit))) m))",
    );
    assert_eq!(d.code, "task.not_sendable");
}

#[test]
fn a_child_fault_fails_its_scope_and_leaks_nothing() {
    let d = fault(
        "",
        "(scope (fn (s) (let ((t (spawn (fn () (panic \"boom\")) s))) 1)))",
    );
    assert_eq!(d.code, "eval.panic");
    assert_eq!(d.message, "boom (in a task spawned in `expr`)");
}

#[test]
fn a_child_fault_cancels_its_siblings_and_the_scope_body() {
    let d = fault(
        "",
        "(scope (fn (s) (let ((a (spawn (fn () (let ((u (sleep 1000))) (println \"late\"))) s)) \
         (b (spawn (fn () (panic \"boom\")) s))) (let ((u (sleep 10))) (println \"after\")))))",
    );
    assert_eq!(d.code, "eval.panic");
    let out = d.hint.unwrap_or_default();
    assert!(!out.contains("late") && !out.contains("after"), "{out}");
}

#[test]
fn faults_in_nested_scopes_propagate() {
    let d = fault(
        "",
        "(scope (fn (s) (await (spawn (fn () (scope (fn (t) (let ((x (spawn (fn () (/ 1 0)) t))) \
         (sleep 5))))) s))))",
    );
    assert_eq!(d.code, "eval.div_by_zero");
}

#[test]
fn more_faults_are_counted() {
    let c = codebase("");
    for seed in 0..20 {
        let d = once(
            &c,
            "(scope (fn (s) (let ((a (spawn (fn () (panic \"a\")) s)) (b (spawn (fn () (panic \"b\")) s))) unit)))",
            &cfg(seed),
        )
        .unwrap_err();
        assert_eq!(d.code, "eval.panic");
        assert!(
            d.message.contains("(and 1 more fault(s) in other tasks)"),
            "{}",
            d.message
        );
    }
}

#[test]
fn cancel() {
    let d = fault(
        "",
        "(scope (fn (s) (let ((t (spawn (fn () (let ((u (sleep 100))) 5)) s)) (u (cancel t))) (await t))))",
    );
    assert_eq!(d.code, "task.cancelled");
    // A task that never reaches a yield point completes anyway.
    assert_eq!(
        value(
            "",
            "(scope (fn (s) (let ((t (spawn (fn () 5) s)) (u (cancel t))) (await t))))"
        ),
        "5"
    );
    // Cancelling a finished task does nothing.
    assert_eq!(
        value(
            "",
            "(scope (fn (s) (let ((t (spawn (fn () 5) s)) (a (await t)) (u (cancel t))) (+ a (await t)))))"
        ),
        "10"
    );
}

#[test]
fn a_cancelled_receiver_leaves_the_channel() {
    // Once the receiver is gone, a rendezvous send has nobody to hand to: deadlock.
    let d = fault(
        "",
        "(let ((c (chan 0)) (u (scope (fn (s) (let ((t (spawn (fn () (recv c)) s)) (y (yield)) \
         (v (cancel t))) unit))))) (send 1 c))",
    );
    assert_eq!(d.code, "deadlock");
}

#[test]
fn faults_that_unwind_release_everything() {
    // Strings, a list and a closure live in the frames being unwound; the leak check after the
    // fault must still find an empty heap.
    let d = fault(
        LIST,
        "(let ((xs (Cons \"a\" (Cons \"b\" (Nil)))) (f (fn (x) (string-append x \"!\")))) \
         (scope (fn (s) (let ((t (spawn (fn () (let ((y (f \"c\"))) (panic y))) s))) (Cons (f \"d\") xs)))))",
    );
    assert_eq!(d.code, "eval.panic");
    let c = codebase("(def deep (fn (n) (+ 1 (deep n))))");
    let shallow = Config {
        max_depth: 1000,
        ..cfg(0)
    };
    let d = once(
        &c,
        "(scope (fn (s) (await (spawn (fn () (deep 1)) s))))",
        &shallow,
    )
    .unwrap_err();
    assert_eq!(d.code, "eval.stack_overflow");
}

#[test]
fn a_cancelled_parked_receiver_leaves_the_channel_at_once() {
    // The cancelled receiver no longer counts for a rendezvous (R7), even before it runs again.
    let d = fault(
        "",
        "(let ((c (chan 0)) (u (scope (fn (s) (let ((t (spawn (fn () (recv c)) s)) (y (sleep 1)) \
         (v (cancel t)) (w (send 1 c))) unit))))) (recv c))",
    );
    assert_eq!(d.code, "deadlock");
}

#[test]
fn a_cancelled_sleeper_leaves_no_timer_behind() {
    // On the real clock, a stale timer would make the scheduler sleep until it before finding
    // the deadlock.
    let c = codebase("");
    let real = Config {
        real_clock: true,
        ..cfg(0)
    };
    let start = std::time::Instant::now();
    let d = once(
        &c,
        "(let ((c (chan 0)) (u (scope (fn (s) (let ((t (spawn (fn () (sleep 3000)) s)) (y (sleep 1)) \
         (v (cancel t))) unit))))) (recv c))",
        &real,
    )
    .unwrap_err();
    assert_eq!(d.code, "deadlock");
    assert!(
        start.elapsed() < Duration::from_secs(1),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn a_fault_reraised_by_await_is_counted_once() {
    let c = codebase(
        "(def boom (fn (s) (spawn (fn () (let ((y (yield))) (panic \"boom\"))) s)))\n\
         (def waiter (fn (s t) (spawn (fn () (scope (fn (s2) (await (spawn (fn () (await t)) s2))))) s)))",
    );
    for seed in 0..50 {
        let d = once(
            &c,
            "(scope (fn (s) (let ((a (boom s)) (b (waiter s a))) (sleep 100))))",
            &cfg(seed),
        )
        .unwrap_err();
        assert_eq!(d.code, "eval.panic");
        assert!(
            !d.message.contains("more fault"),
            "seed {seed}: {}",
            d.message
        );
    }
}

const SLOW: &str = "(def slow (fn (ms v) (let ((u (sleep ms))) v)))\n\
    (def noisy (fn (ms v) (let ((u (sleep ms)) (w (println \"late\"))) v)))\n";

#[test]
fn timeout() {
    assert_eq!(value(SLOW, "(timeout 10 (fn () 7))"), "(Some 7)");
    assert_eq!(
        value(SLOW, "(timeout 1000 (fn () (slow 10 1)))"),
        "(Some 1)"
    );
    assert_eq!(
        all_seeds(SLOW, "(timeout 10 (fn () (noisy 1000 1)))").unwrap(),
        ("(None)".into(), String::new())
    );
    // Completion at the deadline wins (R10).
    assert_eq!(value(SLOW, "(timeout 10 (fn () (slow 10 1)))"), "(Some 1)");
    assert_eq!(
        value(
            SLOW,
            "(let ((r (timeout 50 (fn () (slow 100 1))))) (now-ms))"
        ),
        "50"
    );
    assert_eq!(
        fault(SLOW, "(timeout 10 (fn () (panic \"x\")))").code,
        "eval.panic"
    );
    assert_eq!(
        fault("", "(let ((r (ref 1))) (timeout 10 (fn () (ref-get r))))").code,
        "task.not_sendable"
    );
}

#[test]
fn race() {
    assert_eq!(
        all_seeds(SLOW, "(race (fn () (slow 10 1)) (fn () (noisy 20 2)))").unwrap(),
        ("(Left 1)".into(), String::new())
    );
    assert_eq!(
        value(SLOW, "(race (fn () (noisy 30 1)) (fn () (slow 20 \"b\")))"),
        "(Right \"b\")"
    );
    assert_eq!(
        fault(SLOW, "(race (fn () (panic \"x\")) (fn () (slow 10 2)))").code,
        "eval.panic"
    );
    // Two immediate finishers: either may win, but each seed decides the same way every time.
    let c = codebase("");
    let outs: BTreeSet<String> = (0..50)
        .map(|seed| {
            once(&c, "(race (fn () 1) (fn () 2))", &cfg(seed))
                .unwrap()
                .0
        })
        .collect();
    assert!(outs.is_subset(&["(Left 1)".to_string(), "(Right 2)".to_string()].into()));
}

#[test]
fn a_cancelled_timeout_cancels_its_child() {
    let d = fault(
        SLOW,
        "(scope (fn (s) (let ((a (spawn (fn () (timeout 1000 (fn () (noisy 500 1)))) s)) \
         (b (spawn (fn () (let ((u (sleep 10))) (panic \"boom\"))) s))) unit)))",
    );
    assert_eq!(d.code, "eval.panic");
    assert!(!d.hint.unwrap_or_default().contains("late"));
}

#[test]
fn a_finished_timeout_leaves_no_deadline_behind() {
    // On the real clock, a stale late timer would make the scheduler sleep until it before
    // finding the deadlock.
    let c = codebase("");
    let real = Config {
        real_clock: true,
        ..cfg(0)
    };
    let start = std::time::Instant::now();
    let d = once(
        &c,
        "(let ((r (timeout 3000 (fn () (let ((y (yield))) 1)))) (c (chan 0))) (recv c))",
        &real,
    )
    .unwrap_err();
    assert_eq!(d.code, "deadlock");
    assert!(
        start.elapsed() < Duration::from_secs(1),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn nested_timeouts_expire_innermost_first() {
    // Both deadlines are due at once; one late timer fires at a time, innermost first.
    assert_eq!(
        all_seeds(
            SLOW,
            "(timeout 10 (fn () (timeout 10 (fn () (noisy 20 1)))))"
        )
        .unwrap(),
        ("(Some (None))".into(), String::new())
    );
}

#[test]
fn an_expired_deadline_waits_for_runnable_tasks() {
    assert_eq!(
        value("", "(timeout 0 (fn () (let ((y (yield))) 1)))"),
        "(Some 1)"
    );
    assert_eq!(
        value("", "(timeout -5 (fn () (let ((y (yield))) 1)))"),
        "(Some 1)"
    );
}

#[test]
fn a_busy_task_does_not_starve_a_real_clock_timeout() {
    // R10 holds on the virtual clock only: on the real one a deadline fires while tasks run.
    let c = codebase("(def spin (fn (n) (let ((u (yield))) (spin (+ n 1)))))");
    let real = Config {
        real_clock: true,
        timeout: Duration::from_secs(3),
        ..cfg(0)
    };
    let start = std::time::Instant::now();
    let r = once(&c, "(timeout 50 (fn () (spin 0)))", &real);
    assert_eq!(r.unwrap().0, "(None)");
    assert!(
        start.elapsed() < Duration::from_secs(1),
        "{:?}",
        start.elapsed()
    );
}

#[test]
fn a_caf_initializes_once_for_every_task() {
    let defs = "(def noisy (let ((u (println \"init\")) (v (sleep 5))) 42))";
    assert_eq!(
        all_seeds(
            defs,
            "(scope (fn (s) (let ((a (spawn (fn () noisy) s)) (b (spawn (fn () noisy) s))) (+ (await a) (await b)))))"
        )
        .unwrap(),
        ("84".into(), "init\n".into())
    );
}

#[test]
fn a_caf_needed_by_a_task_it_started_faults() {
    let d = fault(
        "(def g : Int (scope (fn (s) (await (spawn (fn () g) s)))))",
        "g",
    );
    assert_eq!(d.code, "global.cyclic_init");
    // In one task it is still eval.cyclic_init.
    let d = fault("(def a (+ b 1))\n(def b (+ a 1))", "a");
    assert_eq!(d.code, "eval.cyclic_init");
}

#[test]
fn a_child_spawned_before_the_init_may_wait_for_it() {
    let d = "(def g (let ((u (println \"init\")) (v (sleep 5))) 42))";
    assert_eq!(
        all_seeds(
            d,
            "(scope (fn (s) (let ((t (spawn (fn () g) s))) (+ g (await t)))))"
        )
        .unwrap(),
        ("84".into(), "init\n".into())
    );
    let defs = format!("{LIST}(def table (let ((v (sleep 5))) 10))");
    assert_eq!(
        value(
            &defs,
            "(scope (fn (s) (let ((ts (spawn-all s (fn (i) (+ i table)) (Cons 1 (Cons 2 (Nil)))))) \
             (Pair table (await-all ts)))))"
        ),
        "(Pair 10 (Cons 11 (Cons 12 (Nil))))"
    );
}

#[test]
fn a_grandchild_of_the_initializer_still_faults() {
    let d = fault(
        "(def g : Int (scope (fn (s) (await (spawn (fn () (scope (fn (t) (await (spawn (fn () g) t))))) s)))))",
        "g",
    );
    assert_eq!(d.code, "global.cyclic_init");
}

#[test]
fn cafs_waiting_on_each_other_deadlock() {
    let d = fault(
        "(def ga (let ((v (sleep 5))) (+ gb 1)))\n(def gb (let ((v (sleep 5))) (+ ga 1)))",
        "(scope (fn (s) (let ((a (spawn (fn () ga) s)) (b (spawn (fn () gb) s))) (+ (await a) (await b)))))",
    );
    assert_eq!(d.code, "deadlock");
    assert!(d.message.contains("a global's value"), "{}", d.message);
}

#[test]
fn a_cancelled_initializer_is_rerun_by_a_waiter() {
    let d = "(def g (let ((u (println \"init\")) (v (sleep 5))) 42))";
    let c = codebase(d);
    for seed in 0..50 {
        let r = once(
            &c,
            "(scope (fn (s) (let ((a (spawn (fn () (timeout 2 (fn () g))) s)) (b (spawn (fn () g) s))) \
             (Pair (await a) (await b)))))",
            &cfg(seed),
        );
        assert_eq!(r.unwrap().0, "(Pair (None) 42)", "seed {seed}");
    }
}

#[test]
fn reading_a_caf_another_task_computes_inside_a_mutex_faults() {
    let d = "(def g (let ((v (sleep 50))) 42))";
    let e = fault(
        d,
        "(scope (fn (s) (let ((a (spawn (fn () g) s)) (y (sleep 1)) (m (mutex 0))) (with-mutex (fn (n) (Pair n g)) m))))",
    );
    assert_eq!(e.code, "mutex.yield_while_locked");
}

#[test]
fn a_body_fault_counts_child_faults_dropped_while_draining() {
    let expr = "(scope (fn (s) (let ((a (spawn (fn () (panic \"child\")) s))) (panic \"body\"))))";
    let mut noted = 0;
    for seed in 0..50 {
        let d = once(&codebase(""), expr, &cfg(seed)).unwrap_err();
        assert_eq!(d.code, "eval.panic", "seed {seed}");
        assert!(d.message.starts_with("body"), "seed {seed}: {}", d.message);
        if d.message.contains("(and 1 more fault(s) in other tasks)") {
            noted += 1;
        }
    }
    eprintln!("noted on {noted}/50 seeds");
    assert_eq!(noted, 50);
}

#[test]
fn not_sendable_message_is_exact() {
    let d = fault(
        "",
        "(let ((r (ref 0))) (scope (fn (s) (await (spawn (fn () (ref-get r)) s)))))",
    );
    assert_eq!(
        d.message,
        "`spawn`'s thunk holds a Ref or Array, so it cannot be shared with another task"
    );
}

#[test]
fn yield_while_locked_message_is_exact() {
    let d = fault(
        "",
        "(let ((m (mutex 0))) (with-mutex (fn (n) (Pair n (yield))) m))",
    );
    assert_eq!(
        d.message,
        "a with-mutex callback reached a yield point (IO, sleep, yield, await, send, recv, scope, timeout, race or with-mutex)"
    );
}

#[test]
fn only_the_main_task_reads_a_mutable_global() {
    let defs = "(def counter (ref 0))";
    assert_eq!(
        value(defs, "(let ((u (ref-set! 5 counter))) (ref-get counter))"),
        "5"
    );
    // Read once the main task computed it, and first computed by the spawned task itself.
    for expr in [
        "(let ((u (ref-get counter))) (scope (fn (s) (await (spawn (fn () (ref-get counter)) s)))))",
        "(scope (fn (s) (await (spawn (fn () (ref-get counter)) s))))",
    ] {
        let d = fault(defs, expr);
        assert_eq!(d.code, "task.not_sendable");
        assert!(
            d.message
                .starts_with("`counter` holds a Ref or Array, so only the main task can read it"),
            "{}",
            d.message
        );
    }
    // An immutable global is shared freely.
    assert_eq!(
        value(
            "(def k (+ 1 2))",
            "(scope (fn (s) (await (spawn (fn () (+ k 1)) s))))"
        ),
        "4"
    );
}
