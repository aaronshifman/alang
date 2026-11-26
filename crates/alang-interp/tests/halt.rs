use std::time::{Duration, Instant};

use alang_interp::{Config, Halt, eval};
use alang_store::Codebase;

fn cb(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap();
    c
}

/// Requests `h` after `ms`, from another thread.
fn halt_after(h: &Halt, ms: u64) {
    let h = h.clone();
    std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(ms));
        h.request();
    });
}

const SPIN: &str = "(def spin (fn (n) (spin (+ n 1))))";

#[test]
fn a_halt_ends_a_pure_loop_with_the_output_so_far() {
    let c = cb(SPIN);
    let h = Halt::new();
    let config = Config {
        max_steps: u64::MAX,
        timeout: Duration::from_secs(300),
        halt: Some(h.clone()),
        ..Config::default()
    };
    halt_after(&h, 1000);
    let start = Instant::now();
    let ds = eval(&c, "(let ((u (println \"before\"))) (spin 0))", &config).unwrap_err();
    assert!(start.elapsed() < Duration::from_secs(30));
    assert_eq!(ds[0].code, "eval.cancelled", "{ds:#?}");
    assert!(
        ds[0].hint.as_deref().unwrap_or("").contains("before"),
        "{ds:#?}"
    );
}

#[test]
fn a_halt_wakes_a_real_clock_sleep() {
    let c = cb("(def z 0)");
    let h = Halt::new();
    let config = Config {
        real_clock: true,
        timeout: Duration::from_secs(300),
        halt: Some(h.clone()),
        ..Config::default()
    };
    halt_after(&h, 200);
    let start = Instant::now();
    let ds = eval(&c, "(sleep 60000)", &config).unwrap_err();
    assert_eq!(ds[0].code, "eval.cancelled");
    assert!(start.elapsed() < Duration::from_secs(30));
}

#[test]
fn a_halt_requested_before_the_run_cancels_it() {
    let c = cb(SPIN);
    let h = Halt::new();
    h.request();
    let config = Config {
        max_steps: u64::MAX,
        timeout: Duration::from_secs(300),
        halt: Some(h),
        ..Config::default()
    };
    assert_eq!(
        eval(&c, "(spin 0)", &config).unwrap_err()[0].code,
        "eval.cancelled"
    );
}

#[test]
fn the_real_clock_timeout_still_applies() {
    let c = cb("(def z 0)");
    let config = Config {
        real_clock: true,
        timeout: Duration::from_millis(300),
        halt: Some(Halt::new()),
        ..Config::default()
    };
    let start = Instant::now();
    assert_eq!(
        eval(&c, "(sleep 60000)", &config).unwrap_err()[0].code,
        "eval.timeout"
    );
    assert!(start.elapsed() < Duration::from_secs(30));
}

#[test]
fn a_timeout_keeps_the_output_so_far() {
    let c = cb("(def z 0)");
    let config = Config {
        real_clock: true,
        timeout: Duration::from_millis(300),
        ..Config::default()
    };
    let ds = eval(
        &c,
        "(let ((u (println \"before\"))) (sleep 60000))",
        &config,
    )
    .unwrap_err();
    assert_eq!(ds[0].code, "eval.timeout", "{ds:#?}");
    assert!(
        ds[0].hint.as_deref().unwrap_or("").contains("before"),
        "{ds:#?}"
    );
}

#[test]
fn a_cancelled_fault_ends_the_run() {
    assert!(alang_interp::Fault::new("eval.cancelled", "x").ends_run());
}
