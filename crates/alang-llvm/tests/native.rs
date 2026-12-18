#![allow(clippy::result_large_err)]

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::Stdio;

use alang_llvm::*;
use alang_store::Codebase;

pub fn have_clang() -> bool {
    let ok = find_clang().is_some();
    if !ok {
        eprintln!("warning: clang not found; skipping native tests");
    }
    ok
}

/// A fresh temporary directory, removed when dropped.
pub fn scratch() -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix("alang-native-")
        .tempdir()
        .unwrap()
}

/// Builds `main` from `src` into `dir`; the binary's path.
fn build_in(dir: &Path, src: &str) -> PathBuf {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let out = dir.join("prog");
    build(&c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    out
}

/// Builds `main` from `src`, runs it with leak checks: (stdout, stderr, exit status).
pub fn run(src: &str, args: &[&str]) -> (String, String, i32) {
    let dir = scratch();
    let out = build_in(dir.path(), src);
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
fn main_may_not_perform_a_user_effect() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(effect Ask (ask : (-> Int)))").unwrap();
    c.define("(def main (fn () (let ((x (ask))) unit)))")
        .unwrap();
    let ds = build(&c, "main", &scratch().path().join("p")).unwrap_err();
    assert_eq!(ds[0].code, "type.unhandled_effect");
}

#[test]
fn main_must_be_unit_to_unit() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def main (fn (x) (+ x 1)))").unwrap();
    let dir = scratch();
    let ds = build(&c, "main", &dir.path().join("p")).unwrap_err();
    assert_eq!(ds[0].code, "build.main_type");
    let ds = build(&c, "nope", &dir.path().join("p")).unwrap_err();
    assert!(
        ds[0].code.starts_with("resolve.") || ds[0].code == "store.not_found",
        "{ds:?}"
    );
}

/// A build refuses up front when `main` reaches typed holes (TH1), naming each holed definition
/// and its holes; it needs no clang.
#[test]
fn build_refuses_holes_listing_them() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def helper : (-> Int Int) (fn (x) (+ ?acc ?)))\n\
         (def main (fn () (println (show (helper 1)))))",
    )
    .unwrap();
    let ds = build(&c, "main", &scratch().path().join("p")).unwrap_err();
    assert_eq!(ds[0].code, "build.has_holes");
    assert_eq!(
        ds[0].message,
        "`main` reaches definitions with holes: helper (?acc, ?2)"
    );
    assert_eq!(ds[0].path.as_deref(), Some("main"));
    // `main` itself holding one is refused the same way.
    c.update("main", "(def main (fn () ?))").unwrap();
    let ds = build(&c, "main", &scratch().path().join("p")).unwrap_err();
    assert_eq!(
        ds[0].message,
        "`main` reaches definitions with holes: main (?1)"
    );
}

/// The refusal follows `deps` past definitions without holes, and lists a named hole once.
#[test]
fn build_refuses_holes_reached_transitively() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def helper : (-> Int Int) (fn (x) (+ ?acc ?acc)))\n\
         (def mid : (-> Int Int) (fn (x) (helper x)))\n\
         (def main (fn () (println (show (mid 1)))))",
    )
    .unwrap();
    let ds = build(&c, "main", &scratch().path().join("p")).unwrap_err();
    assert_eq!(
        ds[0].message,
        "`main` reaches definitions with holes: helper (?acc)"
    );
}

/// A data type names its canonical-via function rather than depending on it, so one with a
/// hole is found among what the build lowered, not through `deps`.
#[test]
fn build_refuses_holes_behind_a_via_function() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(data D (canonical-via d-rep) (D Int))\n\
         (def d-rep : (-> D Int) (fn (d) (if ? 0 1)))\n\
         (def main (fn () (if (eq (D 1) (D 2)) unit unit)))",
    )
    .unwrap();
    let ds = build(&c, "main", &scratch().path().join("p")).unwrap_err();
    assert_eq!(ds[0].code, "build.has_holes", "{ds:?}");
    assert_eq!(
        ds[0].message,
        "`main` reaches definitions with holes: d-rep (?1)"
    );
}

/// 100M rounds of mutual recursion: `ping` (10 parameters) tail-calls the closure `k`, whose
/// target is only known at run time (`rt_closure_fn` is opaque to LLVM), and `pong` (1 parameter)
/// tail-calls `ping`. Neither can be folded into a loop, so without real tail calls this overflows
/// even the 1 GiB stack (at least two 16-byte frames per round: 3.2 GB).
#[test]
fn deep_mutual_tail_calls_through_closures() {
    if !have_clang() {
        return;
    }
    let src = "(def ping (fn (n k a b c d e f g h) (if (<= n 0) (+ a h) (k n))))\n\
               (def pong (fn (n) (ping (- n 1) pong 1 2 3 4 5 6 7 8)))\n\
               (def main (fn () (if (< (pong 100000000) 10) (println \"ok\") (println \"bad\"))))";
    let t = std::time::Instant::now();
    assert_eq!(run(src, &[]), ("ok\n".into(), String::new(), 0));
    eprintln!("deep_mutual_tail_calls_through_closures: {:?}", t.elapsed());
}

#[test]
fn every_primitive() {
    if !have_clang() {
        return;
    }
    let src = include_str!("../../alang-interp/tests/corpus/prims.alang");
    let expected = include_str!("../../alang-interp/tests/corpus/prims.out");
    assert_eq!(run(src, &[]), (expected.to_string(), String::new(), 0));
    let src = include_str!("../../alang-interp/tests/corpus/structural.alang");
    let expected = include_str!("../../alang-interp/tests/corpus/structural.out");
    assert_eq!(run(src, &[]), (expected.to_string(), String::new(), 0));
    let floats = "(def main (fn () (let ((a (println (show (+. 0.1 0.2)))) (b (println (show (-. 1.0 3.5)))) \
        (c (println (show (*. 1.0e20 10.0)))) (d (println (show (<=. 1.0 1.0)))) (e (println (show (>. 1.0 2.0)))) \
        (f (println (show (>=. 2.0 2.0)))) (g (println (show (float->int (/. 1.0 0.0)))))) unit)))";
    assert_eq!(
        run(floats, &[]).0,
        "0.30000000000000004\n-2.5\n1.0e21\ntrue\nfalse\ntrue\n4611686018427387903\n"
    );
    let arr = "(def main (fn () (let ((a (array-new 2 \"x\")) (u (array-set! 0 \"y\" a)) (w (array-push! \"z\" a)) \
        (r (ref a)) (v (println (show (ref-get r))))) unit)))";
    assert_eq!(run(arr, &[]).0, "(array \"y\" \"x\" \"z\")\n");
    assert_eq!(
        run(
            "(def main (fn () (println (show (array-length (args unit))))))",
            &["a", "b"]
        )
        .0,
        "2\n"
    );
}

/// A C driver around the runtime's `fmt_float`: reads one hex bit pattern per line, prints the
/// formatted double per line.
const FMT_DRIVER: &str = r#"#include "runtime.c"
int main(void) {
    char line[64], out[64];
    static char obuf[1 << 20];
    setvbuf(stdout, obuf, _IOFBF, sizeof obuf);
    while (fgets(line, sizeof line, stdin)) {
        uint64_t b = strtoull(line, NULL, 16);
        double x;
        memcpy(&x, &b, sizeof x);
        fmt_float(x, out);
        fputs(out, stdout);
        fputc('\n', stdout);
    }
    return 0;
}
"#;

/// The runtime's `fmt_float` agrees with `Sexpr::Float(x).to_string()` (Rust's `{:?}` plus the
/// `.0` rule, and `#nan`/`#inf`/`#-inf`) on every power of two ±3 ulps, a million random bit
/// patterns, NaNs of several payloads and known hard cases.
#[test]
#[allow(clippy::excessive_precision)] // the literals are the reviewer's, digit for digit
fn fmt_float_matches_rust_on_a_million_doubles() {
    if !have_clang() {
        return;
    }
    let mut bits: Vec<u64> = [
        2f64.powi(-24),
        2f64.powi(-25),
        1658206780088562.25,
        2.9802322387695312e-8,
        5.684341886080802e-14,
        5.960464477539063e-8,
        0.1,
        0.30000000000000004,
        1e16,
        9007199254740993.0,
        1e-4,
        9.999999999999999e-5,
        1e23,
        f64::MIN_POSITIVE,
        f64::MAX,
        f64::EPSILON,
    ]
    .iter()
    .map(|x| x.to_bits())
    .collect();
    // Every power of two, normal (biased exponent e, zero fraction) and subnormal (1 << k), ±3 ulps.
    let powers = (0..2047u64)
        .map(|e| e << 52)
        .chain((0..52).map(|k| 1u64 << k));
    for p in powers {
        for d in -3i64..=3 {
            if let Some(b) = p.checked_add_signed(d) {
                bits.push(b);
            }
        }
    }
    let mut s: u64 = 0x9E37_79B9_7F4A_7C15;
    for _ in 0..1_000_000 {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        bits.push(s);
    }
    let n = bits.len();
    bits.extend(bits.clone().into_iter().map(|b| b ^ (1 << 63)));
    // Non-finite patterns stay in: every NaN (any sign or payload) prints `#nan` in both, and
    // the infinities `#inf` and `#-inf`.
    bits.extend([
        0x7FF0_0000_0000_0001,
        0xFFF8_0000_0000_0000,
        0x7FFF_FFFF_FFFF_FFFF,
    ]);
    assert!(bits.len() >= 1_000_000, "{n}");

    let dir = scratch();
    std::fs::write(dir.path().join("driver.c"), FMT_DRIVER).unwrap();
    let input: String = bits.iter().map(|b| format!("{b:016x}\n")).collect();
    std::fs::write(dir.path().join("in.txt"), input).unwrap();
    let o = Command::new(find_clang().unwrap())
        .args(["-O2", "-std=c11", "-DALANG_FMT_TEST", "-I"])
        .arg(env!("CARGO_MANIFEST_DIR"))
        .arg(dir.path().join("driver.c"))
        .arg("-o")
        .arg(dir.path().join("fmt"))
        .args(["-lm", "-lpthread"])
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let o = Command::new(dir.path().join("fmt"))
        .stdin(std::fs::File::open(dir.path().join("in.txt")).unwrap())
        .output()
        .unwrap();
    assert!(o.status.success());
    let out = String::from_utf8(o.stdout).unwrap();
    let got: Vec<&str> = out.lines().collect();
    assert_eq!(got.len(), bits.len());
    let mismatches: Vec<String> = bits
        .iter()
        .zip(&got)
        .filter_map(|(b, g)| {
            let want = alang_syntax::Sexpr::Float(f64::from_bits(*b)).to_string();
            (want != *g).then(|| format!("{b:016x}: rust {want}, runtime {g}"))
        })
        .collect();
    eprintln!(
        "fmt_float: {} doubles compared, {} mismatches",
        bits.len(),
        mismatches.len()
    );
    assert!(
        mismatches.is_empty(),
        "{} mismatches, e.g.\n{}",
        mismatches.len(),
        mismatches[..mismatches.len().min(20)].join("\n")
    );
}

/// Output printed before a stack overflow reaches stdout although the process ends in a signal handler.
#[test]
fn output_survives_stack_overflow() {
    if !have_clang() {
        return;
    }
    let (out, err, code) = run(
        // Not `(+ 1 (f n))`: LLVM turns that into a constant-stack loop (P1 F4).
        "(def f (fn (n) (string-append \"x\" (f n))))\n\
         (def main (fn () (let ((u (println \"before\")) (x (f 0))) unit)))",
        &[],
    );
    assert_eq!((out.as_str(), code), ("before\n", 101));
    assert!(err.starts_with("error[eval.stack_overflow]"), "{err}");
}

/// `exit n` exits with n when it fits a status byte, otherwise 255.
#[test]
fn exit_statuses() {
    if !have_clang() {
        return;
    }
    for (n, status) in [("0", 0), ("7", 7), ("255", 255), ("256", 255), ("-1", 255)] {
        let src = format!("(def main (fn () (let ((u (print \"x\"))) (exit {n}))))");
        assert_eq!(
            run(&src, &[]),
            ("x".into(), String::new(), status),
            "exit {n}"
        );
    }
}

/// `panic` prints its whole message, NUL bytes included.
#[test]
fn panic_message_keeps_nul_bytes() {
    if !have_clang() {
        return;
    }
    let (_, err, code) = run(
        "(def main (fn () (panic (string-append \"a\" (string-append (char->string (int->char 0)) \"b\")))))",
        &[],
    );
    assert_eq!(code, 101);
    assert!(
        err.starts_with("error[eval.panic]: a\0b (in `main`)"),
        "{err:?}"
    );
}

/// Only string-append, array-new and array-push enforce the allocation limit: `show` of a string
/// at the limit makes a longer one.
#[test]
fn show_is_not_limited() {
    if !have_clang() {
        return;
    }
    let src = "(def rep (fn (s n) (if (<= n 0) \"\" (if (eq (% n 2) 0) \
                 (let ((h (rep s (/ n 2)))) (string-append h h)) (string-append s (rep s (- n 1)))))))\n\
               (def main (fn () (println (show (string-length (show (rep \"a\" 100000000)))))))";
    assert_eq!(run(src, &[]), ("100000002\n".into(), String::new(), 0));
}

/// A closed stdout neither kills the program (SIGPIPE) nor makes it fail: write errors are ignored.
#[test]
fn closed_stdout_is_ignored() {
    if !have_clang() {
        return;
    }
    let dir = scratch();
    let prog = build_in(
        dir.path(),
        "(def loop (fn (n) (if (<= n 0) unit (let ((u (println \"spam spam spam spam\"))) (loop (- n 1))))))\n\
         (def main (fn () (loop 100000)))",
    );
    let mut child = Command::new(&prog)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    drop(child.stdout.take());
    let mut err = String::new();
    child
        .stderr
        .take()
        .unwrap()
        .read_to_string(&mut err)
        .unwrap();
    let status = child.wait().unwrap();
    assert_eq!((status.code(), err.as_str()), (Some(0), ""));
}

#[test]
fn quotes_at_runtime_are_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define("(def main (fn () (println (show (quote 1)))))")
        .unwrap();
    let d = scratch();
    let ds = build(&c, "main", &d.path().join("p")).unwrap_err();
    assert_eq!(ds[0].code, "build.quote_at_runtime");
}
