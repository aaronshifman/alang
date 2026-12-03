//! Debug sessions across tasks, run limits and idle timeouts (debugger spec §3, A8, A9, A12).
mod common;

use std::time::Duration;

use alang_interp::debug::*;
use alang_interp::*;
use common::*;

#[test]
fn stepping_across_tasks_is_deterministic_and_says_which_task() {
    let defs = "(def work (fn (n) (+ n 1)))\n(def go (fn (u) (scope (fn (s) (let ((a (spawn (fn () (work 1)) s)) (b (spawn (fn () (work 2)) s))) (+ (await a) (await b)))))))";
    let run = || {
        let config = Config { seed: 7, ..long() };
        let (_cb, mut s, _, _) = session_opts(defs, "(go unit)", with_config(config));
        let mut seen = Vec::new();
        loop {
            let r = s.step(Mode::Step).unwrap();
            match &r.stop {
                Stop::Paused(l) => seen.push(l.render()),
                _ => {
                    seen.push(format!("{:?}", r.stop));
                    break;
                }
            }
        }
        seen
    };
    let a = run();
    assert_eq!(a, run());
    assert!(
        a.iter().any(|l| l.contains("(task 1, spawned in `go`)")),
        "{a:#?}"
    );
    assert!(
        a.iter().any(|l| l.contains("(task 2, spawned in `go`)")),
        "{a:#?}"
    );
    assert_eq!(a.last().unwrap(), "Value(\"5\")");
}

#[test]
fn a_fault_in_a_task_is_a_resumable_stop() {
    let defs = "(def go (fn (u) (scope (fn (s) (let ((a (spawn (fn () (/ 1 0)) s))) (await a))))))";
    let (_cb, mut s, _, _) = session_cb(defs, "(go unit)");
    let r = s.step(Mode::Continue).unwrap();
    assert!(
        matches!(&r.stop, Stop::Fault { code, last: false, .. } if code == "eval.div_by_zero"),
        "{r:?}"
    );
    // Continuing re-raises it in the entry task (final).
    let r = s.step(Mode::Continue).unwrap();
    assert!(
        matches!(&r.stop, Stop::Fault { code, last: true, .. } if code == "eval.div_by_zero"),
        "{r:?}"
    );
    // It reaches the root through the scope's close, which the hook never sees raised: the
    // run is over, so the report says so and the session has ended.
    assert!(r.last, "{r:?}");
    assert!(s.is_ended());
    assert_eq!(s.frames(), Err(DebugError::Ended));
}

#[test]
fn a_deadlock_ends_the_run_with_the_deadlock_report() {
    let (_cb, mut s, _, _) = session_cb(
        "(def go (fn (u) (let ((c (chan 0))) (recv c))))",
        "(go unit)",
    );
    let r = s.step(Mode::Continue).unwrap();
    assert!(
        matches!(&r.stop, Stop::Fault { code, last: true, message, .. }
            if code == "deadlock" && message.starts_with("every task is blocked")),
        "{r:?}"
    );
}

#[test]
fn the_step_budget_is_the_eval_budget() {
    let config = Config {
        max_steps: 2_000,
        ..long()
    };
    let (_cb, mut s, _, _) = session_opts(
        "(def spin (fn (n) (spin (+ n 1))))",
        "(spin 0)",
        with_config(config),
    );
    let r = s.step(Mode::Continue).unwrap();
    assert!(
        matches!(&r.stop, Stop::Fault { code, last: true, .. } if code == "eval.budget_exceeded"),
        "{r:?}"
    );
}

#[test]
fn time_spent_paused_is_not_running_time() {
    // About 100 000 steps (well under the 1 s timeout when running) run after the first stop.
    // The session sits paused there for over 1 s, answering inspection commands: the pause
    // loop takes the time before and between commands off the deadline (`not_running`), or
    // the run would end with eval.timeout at its next deadline check.
    let config = Config {
        timeout: Duration::from_secs(1),
        ..Config::default()
    };
    let (cb, mut s, _, _) = session_opts(
        "(def done (fn (x) x))\n(def count (fn (n) (if (< n 1) (done 0) (count (- n 1)))))",
        "(count 20000)",
        with_config(config),
    );
    s.set_breaks(vec![brk(&cb, 1, "done")]).unwrap();
    let paused = std::time::Instant::now();
    while paused.elapsed() < Duration::from_millis(1200) {
        assert!(!s.frames().unwrap().is_empty());
        std::thread::sleep(Duration::from_millis(100));
    }
    assert_eq!(
        steps(&mut s, &[Mode::Continue, Mode::Continue]),
        ["in done: x", "value 0"]
    );
}

#[test]
fn an_idle_session_ends() {
    let opts = Opts {
        idle: Duration::from_millis(200),
        ..Opts::default()
    };
    let (_cb, mut s, _, _) = session_opts("(def f (fn (x) x))", "(f 1)", opts);
    std::thread::sleep(Duration::from_millis(500));
    assert_eq!(s.step(Mode::Step).unwrap_err(), DebugError::Ended);
    assert!(s.is_ended());
}

#[test]
fn the_real_clock_stands_still_while_paused() {
    // On the real clock, `now-ms`, `sleep` and `timeout` count running time only, like the
    // deadline (A12). Paused 1.5 s at `mark`: had the clock run on, the 1000 ms timeout would
    // already have passed when the 300 ms sleep starts, and it would give up (`None`).
    let config = Config {
        real_clock: true,
        ..long()
    };
    let (cb, mut s, _, _) = session_opts(
        "(def mark (fn (u) u))\n(def go (fn (u) (let ((a (now-ms)) (r (timeout 1000 (fn () (let ((v (mark unit))) (sleep 300)))))) (match r ((Some x) (- (now-ms) a)) ((None) -1)))))",
        "(go unit)",
        with_config(config),
    );
    s.set_breaks(vec![brk(&cb, 1, "mark")]).unwrap();
    assert!(
        steps(&mut s, &[Mode::Continue])[0].starts_with("in mark"),
        "paused at the breakpoint"
    );
    std::thread::sleep(Duration::from_millis(1500));
    let end = steps(&mut s, &[Mode::Continue]);
    let elapsed: i64 = end[0]
        .strip_prefix("value ")
        .unwrap_or_else(|| panic!("{end:?}"))
        .parse()
        .unwrap();
    // The 300 ms sleep, and none of the 1.5 s pause (wide margins either way).
    assert!((300..1300).contains(&elapsed), "{elapsed}");
}
