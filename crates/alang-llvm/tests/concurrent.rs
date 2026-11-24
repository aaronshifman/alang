#![allow(clippy::result_large_err)]

mod support;
use support::*;

/// Sequential programs run as the root task under any number of workers, and deep recursion
/// still fits main's 1 GiB stack.
#[test]
fn sequential_programs_run_on_the_root_fiber() {
    if !have_clang() {
        return;
    }
    let c = codebase(
        "(def sum-to (fn (n) (if (<= n 0) 0 (+ n (sum-to (- n 1))))))\n\
         (def main (fn () (println (show (sum-to 1000000)))))",
    );
    let b = build_main(&c);
    for threads in [1, 2, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            ("500000500000\n", "", 0)
        );
    }
}

/// A bad ALANG_THREADS falls back to the number of cores.
#[test]
fn bad_thread_counts_fall_back() {
    if !have_clang() {
        return;
    }
    let b = build_main(&codebase("(def main (fn () (println \"hi\")))"));
    for bad in ["0", "-3", "lots", "100000"] {
        let o = std::process::Command::new(&b.path)
            .env("ALANG_THREADS", bad)
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&o.stdout), "hi\n", "{bad}");
    }
}

/// Overflowing the root fiber's stack hits its guard page, which every worker's own signal stack
/// reports, whichever worker runs the root.
#[test]
fn root_fiber_overflow_is_reported_on_any_worker() {
    if !have_clang() {
        return;
    }
    let b = build_main(&codebase(
        "(def f (fn (n) (+ 1 (f n))))\n\
         (def main (fn () (let ((u (println \"before\")) (x (f 0))) unit)))",
    ));
    for threads in [1, 2, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!((r.stdout.as_str(), r.code), ("before\n", 101), "{threads}");
        assert!(
            r.stderr
                .starts_with("error[eval.stack_overflow]: the call stack overflowed"),
            "{}",
            r.stderr
        );
    }
}
