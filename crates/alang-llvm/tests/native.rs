#![allow(clippy::result_large_err)]

use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use alang_llvm::*;
use alang_store::Codebase;

static N: AtomicUsize = AtomicUsize::new(0);

pub fn have_clang() -> bool {
    let ok = find_clang().is_some();
    if !ok {
        eprintln!("warning: clang not found; skipping native tests");
    }
    ok
}

pub fn scratch() -> PathBuf {
    let d = std::env::temp_dir().join(format!(
        "alang-native-{}-{}",
        std::process::id(),
        N.fetch_add(1, Ordering::SeqCst)
    ));
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Builds `main` from `src`, runs it with leak checks: (stdout, stderr, exit status).
pub fn run(src: &str, args: &[&str]) -> (String, String, i32) {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let out = scratch().join("prog");
    build(&c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let o = Command::new(&out)
        .args(args)
        .env("ALANG_CHECK_LEAKS", "1")
        .output()
        .unwrap();
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
        o.status.code().unwrap_or(-1),
    )
}

#[test]
fn hello_and_tail_loops() {
    if !have_clang() {
        return;
    }
    assert_eq!(
        run("(def main (fn () (println \"hello\")))", &[]),
        ("hello\n".into(), String::new(), 0)
    );
    let src = "(def loop (fn (n acc) (if (<= n 0) acc (loop (- n 1) (+ acc 1)))))\n\
               (def main (fn () (if (< (loop 1000000 0) 1000001) (println \"ok\") (println \"bad\"))))";
    assert_eq!(run(src, &[]).0, "ok\n");
}

#[test]
fn exit_and_faults() {
    if !have_clang() {
        return;
    }
    assert_eq!(run("(def main (fn () (exit 7)))", &[]).2, 7);
    let (out, err, code) = run(
        "(def main (fn () (let ((u (print \"before\")) (x (/ 1 0))) unit)))",
        &[],
    );
    assert_eq!((out.as_str(), code), ("before", 101));
    assert!(
        err.starts_with("error[eval.div_by_zero]: division by zero (in `main`)"),
        "{err}"
    );
}

#[test]
fn data_closures_and_cafs() {
    if !have_clang() {
        return;
    }
    let src = "(data (List a) (Nil) (Cons a (List a)))\n\
        (def len (fn (xs) (match xs ((Nil) 0) ((Cons _ t) (+ 1 (len t))))))\n\
        (def three (Cons \"a\" (Cons \"b\" (Cons \"c\" (Nil)))))\n\
        (def adder (fn (n) (fn (m) (+ n m))))\n\
        (def main (fn ()\n\
          (let ((a (if (< (len three) 4) (println \"three\") (println \"wrong\")))\n\
                (b (if (< ((adder 40) 2) 43) (println \"forty-two\") (println \"wrong\")))\n\
                (c (match three ((Cons x _) (println x)) ((Nil) (println \"empty\")))))\n\
            unit)))";
    assert_eq!(
        run(src, &[]),
        ("three\nforty-two\na\n".into(), String::new(), 0)
    );
    let (_, err, code) = run(
        "(def a (+ b 1))\n(def b (+ a 1))\n(def main (fn () (if (< a 0) unit unit)))",
        &[],
    );
    assert_eq!(code, 101);
    assert!(err.starts_with("error[eval.cyclic_init]"), "{err}");
}

#[test]
fn main_must_be_unit_to_unit() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def main (fn (x) (+ x 1)))").unwrap();
    let ds = build(&c, "main", &scratch().join("p")).unwrap_err();
    assert_eq!(ds[0].code, "build.main_type");
    let ds = build(&c, "nope", &scratch().join("p")).unwrap_err();
    assert!(
        ds[0].code.starts_with("resolve.") || ds[0].code == "store.not_found",
        "{ds:?}"
    );
}
