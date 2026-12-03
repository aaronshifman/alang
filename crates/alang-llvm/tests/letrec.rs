#![allow(clippy::result_large_err)]
//! LR1: `letrec` groups natively, against the interpreter, under 1, 2 and 8 workers with the
//! leak check (spec §6 AM2: group closures hold no member, so reference counting frees them).

mod support;
use support::*;

const PROGRAM: &str = r#"(data (List a) (Nil) (Cons a (List a)))

(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1)))))
                          (od (fn (k) (if (eq k 0) false (ev (- k 1))))))
  (ev n))))

(def count (fn (n) (letrec ((go (fn (k acc) (if (eq k 0) acc (go (- k 1) (+ acc 1)))))) (go n 0))))

(def mk (fn (k) (letrec ((f (fn (n) (if (eq n 0) k (g (- n 1)))))
                         (g (fn (n) (f n))))
  g)))

(def first (fn (xs) (match xs ((Cons h _) h) ((Nil) (fn (n) 0)))))

(def rep (fn (s n) (letrec ((go (fn (k acc) (if (eq k 0) acc (go (- k 1) (string-append acc s))))))
  (go n ""))))

(def main (fn ()
  (do (println (show (ev? 100001)))
      (println (show (count 100000)))
      (println (show ((mk 7) 5)))
      (println (show ((first (Cons (mk 3) (Cons (mk 4) (Nil)))) 9)))
      (let ((r (ref (mk 1)))) (println (show ((ref-get r) 2))))
      (println (rep "ab" 3)))))
"#;

#[test]
fn letrec_agrees_with_the_interpreter() {
    if !have_clang() {
        return;
    }
    let out = agrees(PROGRAM);
    assert_eq!(out, "false\n100000\n7\n3\n1\nababab\n");
}

/// A million mutual and ten million local tail calls: constant stack natively (beyond the
/// interpreter's default step budget, so not compared with it; `alang-interp/tests/letrec.rs`
/// runs past its frame limit there).
#[test]
fn deep_local_tail_recursion_runs_natively() {
    if !have_clang() {
        return;
    }
    let b = build_main(&codebase(
        &PROGRAM
            .replace("(ev? 100001)", "(ev? 1000001)")
            .replace("(count 100000)", "(count 10000000)"),
    ));
    for threads in [1, 2, 8] {
        let r = run_with_timeout(&b.path, threads, &here(), LIMIT);
        assert_eq!(
            (r.stdout.as_str(), r.stderr.as_str(), r.code),
            ("false\n10000000\n7\n3\n1\nababab\n", "", 0),
            "ALANG_THREADS={threads}"
        );
    }
}
