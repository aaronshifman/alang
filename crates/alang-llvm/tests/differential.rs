#![allow(clippy::result_large_err)]

use std::path::Path;
use std::process::Command;

use alang_interp::{CapturedIo, Config, EvalOutcome, eval};
use alang_llvm::*;
use alang_store::Codebase;

fn have_clang() -> bool {
    let ok = find_clang().is_some();
    if !ok {
        eprintln!("warning: clang not found; skipping differential tests");
    }
    ok
}

fn interp_dir() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../alang-interp")
}

/// Builds and runs `main` from the interpreter crate's directory (for relative fixture paths).
fn native(c: &Codebase, args: &[&str]) -> (String, String, i32) {
    let d = tempfile::Builder::new()
        .prefix("alang-diff-")
        .tempdir()
        .unwrap();
    let out = d.path().join("prog");
    build(c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let o = Command::new(&out)
        .args(args)
        .current_dir(interp_dir())
        .env("ALANG_CHECK_LEAKS", "1")
        .output()
        .unwrap();
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
        o.status.code().unwrap_or(-1),
    )
}

fn codebase(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap_or_else(|ds| panic!("{ds:#?}"));
    c
}

/// Every interpreter corpus program prints the same thing natively, exits 0 and leaks nothing.
#[test]
fn corpus_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let dir = interp_dir().join("tests/corpus");
    let mut ran = 0;
    let mut paths: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    paths.sort();
    for p in paths
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "alang"))
    {
        let c = codebase(&std::fs::read_to_string(&p).unwrap());
        let expected = std::fs::read_to_string(p.with_extension("out")).unwrap();
        let (out, err, code) = native(&c, &[]);
        assert_eq!(
            (out.as_str(), err.as_str(), code),
            (expected.as_str(), "", 0),
            "{}",
            p.display()
        );
        ran += 1;
    }
    // keep in sync with the interpreter corpus test's corpus count
    assert_eq!(ran, 23);
}

/// A canonical function that compares values of its own type: `compare`, `eq`, `show` and `hash`
/// each run it more than 64 deep (L1 A6). Each row is (source, code, same message).
const CANONICAL_FAULTS: [(&str, &str, bool); 4] = [
    (
        "(data D (canonical-via d-rep) (D Int))\n(def d-rep (fn (d) (if (eq d (D 1)) 0 1)))\n\
         (def main (fn () (let ((x (compare (D 2) (D 3)))) unit)))",
        "eval.stack_overflow",
        true,
    ),
    (
        "(data D (canonical-via d-rep) (D Int))\n(def d-rep (fn (d) (if (eq d (D 1)) 0 1)))\n\
         (def main (fn () (let ((x (eq (D 2) (D 3)))) unit)))",
        "eval.stack_overflow",
        true,
    ),
    (
        "(data D (canonical-via d-rep) (D Int))\n(def d-rep (fn (d) (if (eq d (D 1)) 0 1)))\n\
         (def main (fn () (let ((x (show (D 2)))) unit)))",
        "eval.stack_overflow",
        true,
    ),
    (
        "(data D (canonical-via d-rep) (D Int))\n(def d-rep (fn (d) (if (eq d (D 1)) 0 1)))\n\
         (def main (fn () (let ((x (hash (D 2)))) unit)))",
        "eval.stack_overflow",
        true,
    ),
];

/// A fault inside a canonical function unwinds through the C walks and the frames that called
/// `eq`, `show` and `hash` without leaking (L1 A5): `native` runs with `ALANG_CHECK_LEAKS=1`.
#[test]
fn canonical_faults_leak_nothing() {
    if !have_clang() {
        return;
    }
    for (src, code, _) in CANONICAL_FAULTS {
        let (_, err, status) = native(&codebase(src), &[]);
        assert_eq!(status, 101, "{src}: {err}");
        assert!(err.starts_with(&format!("error[{code}]")), "{src}: {err}");
        assert!(!err.contains("leaked"), "{src}: {err}");
    }
}

/// Each fault has the same code in both backends.
#[test]
fn faults_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let cases = [
        (
            "(def main (fn () (let ((x (/ 1 0))) unit)))",
            "eval.div_by_zero",
            false,
        ),
        (
            "(def main (fn () (let ((x (% 1 0))) unit)))",
            "eval.div_by_zero",
            false,
        ),
        (
            "(def main (fn () (let ((x ((fn (a b) (/ a b)) 7 0))) unit)))",
            "eval.div_by_zero",
            false,
        ),
        (
            "(def main (fn () (let ((x ((fn (a b) (% a b)) -7 0))) unit)))",
            "eval.div_by_zero",
            false,
        ),
        (
            "(def main (fn () (let ((x (array-set! 9 false (array-new 1 true)))) unit)))",
            "eval.index_out_of_bounds",
            false,
        ),
        (
            "(def main (fn () (let ((x (array-get 5 (array-new 1 0)))) unit)))",
            "eval.index_out_of_bounds",
            false,
        ),
        (
            "(def main (fn () (let ((x (array-new -1 0))) unit)))",
            "eval.index_out_of_bounds",
            false,
        ),
        (
            "(def main (fn () (let ((x (string-char-at 1 \"é\"))) unit)))",
            "eval.string_index",
            false,
        ),
        (
            "(def main (fn () (let ((x (substring 2 1 \"abc\"))) unit)))",
            "eval.string_index",
            false,
        ),
        (
            "(def main (fn () (let ((x (int->char -1))) unit)))",
            "eval.invalid_char",
            false,
        ),
        ("(def main (fn () (panic \"boom\")))", "eval.panic", false),
        (
            "(def a (+ b 1))\n(def b (+ a 1))\n(def main (fn () (let ((x a)) unit)))",
            "eval.cyclic_init",
            false,
        ),
        (
            "(def main (fn () (let ((x (array-new 4611686018427387903 0))) unit)))",
            "eval.out_of_memory",
            false,
        ),
        (
            // Not `(+ 1 (f n))`: with no counting on Ints (P1 F4), LLVM turns that recursion
            // into a loop with an accumulator, which runs forever in constant stack.
            "(def f (fn (n) (string-append \"x\" (f n))))\n(def main (fn () (let ((x (f 0))) unit)))",
            "eval.stack_overflow",
            false,
        ),
        (
            "(def main (fn () (let ((x (shift-left 63 1))) unit)))",
            "int.bad_shift",
            true,
        ),
        (
            "(def main (fn () (let ((x (shift-right -1 1))) unit)))",
            "int.bad_shift",
            true,
        ),
        (
            "(def main (fn () (let ((x (shift-right-logical 63 1))) unit)))",
            "int.bad_shift",
            true,
        ),
        (
            "(def main (fn () (let ((x (shift-left -4611686018427387904 1))) unit)))",
            "int.bad_shift",
            true,
        ),
        (
            "(def main (fn () (let ((x (shift-right 4611686018427387903 1))) unit)))",
            "int.bad_shift",
            true,
        ),
        (
            "(def main (fn () (let ((x (bytes-get 1 #x\"00\"))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (bytes-get -1 #x\"00\"))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (bytes-slice 2 1 #x\"0011\"))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (bytes-slice 0 3 #x\"0011\"))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (bytes-slice -1 1 #x\"0011\"))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (bytes-from-array (array-new 1 256)))) unit)))",
            "eval.bad_byte",
            true,
        ),
        (
            "(def main (fn () (let ((a (array-new 3 0)) (u (array-set! 2 -1 a)) (x (bytes-from-array a))) unit)))",
            "eval.bad_byte",
            true,
        ),
        // P2: out of bounds on a bit-packed (Array Bool), below 0, at the length, far past it
        // and past a pushed element, gives the word array's code and message.
        (
            "(def main (fn () (let ((x (array-get -1 (array-new 9 true)))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (array-get 9 (array-new 9 true)))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (array-set! 4611686018427387903 false (array-new 9 true)))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((a (array-new 8 false)) (u (array-push! true a)) (x (array-set! 9 true a))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (array-get -4611686018427387904 (array-new 0 false)))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        // P2: the inline bounds check on word arrays (Int and String), at both ends and far out.
        (
            "(def main (fn () (let ((x (array-get -4611686018427387904 (array-new 3 7)))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (array-get 3 (array-new 3 \"s\")))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (array-set! -1 5 (array-new 3 7)))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        (
            "(def main (fn () (let ((x (array-set! 4611686018427387903 \"t\" (array-new 3 \"s\")))) unit)))",
            "eval.index_out_of_bounds",
            true,
        ),
        // Doubling one byte 27 times: the last append, 2^27 bytes, is over the limit of 10^8.
        (
            "(def dbl (fn (b k) (if (<= k 0) b (dbl (bytes-append b b) (- k 1)))))\n\
             (def main (fn () (let ((x (dbl #x\"00\" 27))) unit)))",
            "eval.out_of_memory",
            true,
        ),
    ]
    .into_iter()
    .chain(CANONICAL_FAULTS)
    .collect::<Vec<_>>();
    // A generous wall-clock budget: under load, the default 5 s could turn the deep recursion
    // of the stack-overflow case into `eval.timeout`.
    let config = Config {
        timeout: std::time::Duration::from_secs(300),
        ..Config::default()
    };
    for (src, code, same_message) in cases {
        let c = codebase(src);
        let ds = eval(&c, "(main unit)", &config).unwrap_err();
        assert_eq!(ds[0].code, code, "interpreter: {src}");
        let (_, err, status) = native(&c, &[]);
        assert_eq!(status, 101, "{src}: {err}");
        assert!(err.starts_with(&format!("error[{code}]")), "{src}: {err}");
        // A row flagged `same_message` (the bad-shift and Bytes faults, whose messages name the
        // operands) must give the native message the interpreter gives. The interpreter's message
        // ends with its own location, ` (in `f`, #hash)`. This assumes the fault is raised in the
        // main task: a spawned task's adds `(in a task spawned in …)`.
        if same_message {
            let (message, at) = ds[0]
                .message
                .split_once(" (in `")
                .unwrap_or_else(|| panic!("{src}: no location in {:?}", ds[0].message));
            let def = at
                .split('`')
                .next()
                .unwrap_or_else(|| panic!("{src}: no definition in {at:?}"));
            let want = format!("error[{code}]: {message} (in `{def}`)");
            assert_eq!(err.lines().next(), Some(want.as_str()), "{src}");
        }
    }
}

/// `show` on floats matches the interpreter (Rust's `{:?}` plus the `.0` rule) byte for byte.
#[test]
fn float_formatting_matches() {
    if !have_clang() {
        return;
    }
    let xs = [
        "0.0",
        "-0.0",
        "1.0",
        "-2.5",
        "0.1",
        "0.30000000000000004",
        "123.456",
        "1.0e15",
        "1.0e16",
        "1.5e16",
        "0.0001",
        "0.00001",
        "9.9e-5",
        "1.0e-7",
        "1.5e-7",
        "5.0e-324",
        "1.7976931348623157e308",
        "3.141592653589793",
        "100.0",
        "1.0e21",
        "123456789.125",
        "2.2250738585072014e-308",
        "5.960464477539063e-8",
        "2.9802322387695313e-8",
        "1658206780088562.25",
        "2.9802322387695312e-8",
        "#nan",
        "#inf",
        "#-inf",
        "(/. 0.0 0.0)",
    ];
    let body: Vec<String> = xs
        .iter()
        .enumerate()
        .map(|(i, x)| format!("(u{i} (println (show {x})))"))
        .collect();
    let src = format!("(def main (fn () (let ({}) unit)))", body.join(" "));
    let c = codebase(&src);
    let interp = eval(&c, "(main unit)", &Config::default()).unwrap();
    assert_eq!(interp.outcome, EvalOutcome::Value("unit".into()));
    let (out, err, code) = native(&c, &[]);
    assert_eq!((out, err, code), (interp.stdout, String::new(), 0));
}

/// Tail calls run in constant stack: 50M iterations would overflow even the 1 GiB stack.
#[test]
fn tail_calls_are_real() {
    if !have_clang() {
        return;
    }
    let c = codebase(
        "(def spin (fn (n) (if (<= n 0) \"done\" (spin (- n 1)))))\n(def main (fn () (println (spin 50000000))))",
    );
    assert_eq!(native(&c, &[]), ("done\n".into(), String::new(), 0));
}

#[test]
fn args_reach_the_program() {
    if !have_clang() {
        return;
    }
    let c = codebase(
        "(def main (fn () (let ((a (args unit))) (println (string-append (array-get 0 a) (array-get 1 a))))))",
    );
    assert_eq!(native(&c, &["x", "y"]).0, "xy\n");
}

/// A cyclic global faults in the code that referenced it, as in the interpreter.
#[test]
fn cyclic_init_blames_the_referencing_definition() {
    if !have_clang() {
        return;
    }
    let c = codebase("(def a (+ b 1))\n(def b (+ a 1))\n(def main (fn () (let ((x a)) unit)))");
    let ds = eval(&c, "(main unit)", &Config::default()).unwrap_err();
    assert_eq!(ds[0].code, "eval.cyclic_init");
    // The interpreter locates the fault at the reference, in the definition its message names.
    assert_eq!(ds[0].path.as_deref(), Some("b/body/arg[0]"));
    let blamed = ds[0].message.split("(in `").nth(1).unwrap();
    let blamed = &blamed[..blamed.find('`').unwrap()];
    assert_eq!(blamed, "b");
    let (_, err, status) = native(&c, &[]);
    assert_eq!(status, 101);
    assert!(
        err.starts_with(&format!(
            "error[eval.cyclic_init]: `a` needs its own value while computing it (in `{blamed}`)"
        )),
        "{blamed}: {err}"
    );
}

/// Runs `(main unit)` in the interpreter and natively, and asserts they print the same thing,
/// exit 0, and write nothing to stderr. Returns the output.
fn same_output(src: &str) -> String {
    let c = codebase(src);
    let interp = eval(&c, "(main unit)", &Config::default()).unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(interp.outcome, EvalOutcome::Value("unit".into()));
    let (out, err, code) = native(&c, &[]);
    assert_eq!(
        (out.as_str(), err.as_str(), code),
        (interp.stdout.as_str(), "", 0),
        "{src}"
    );
    out
}

/// Runs each expression in `exprs` in both backends, printing `show` and `hash` of its result,
/// in programs of at most 100 lines each, and asserts the same output.
fn same_results(exprs: &[String]) {
    for chunk in exprs.chunks(100) {
        let body: Vec<String> = chunk
            .iter()
            .enumerate()
            .map(|(i, e)| {
                format!(
                    "(u{i} (let ((r {e})) (println (string-append \"{label} \" (string-append (show r) (string-append \" \" (show (hash r))))))))",
                    label = e.replace('\\', "\\\\").replace('"', "\\\"")
                )
            })
            .collect();
        same_output(&format!(
            "(def main (fn () (let ({}) unit)))",
            body.join(" ")
        ));
    }
}

const FLOAT_EDGES: [&str; 16] = [
    "0.0",
    "-0.0",
    "1.0",
    "-1.0",
    "0.5",
    "2.5",
    "-2.5",
    "3.0",
    "1.0e-310",
    "-1.0e-310",
    "1.0e300",
    "#inf",
    "#-inf",
    "#nan",
    "0.1",
    "100.0",
];

/// Every one-argument float function agrees with the interpreter bit for bit (`show` and `hash`
/// of each result) over the edge corpus.
#[test]
fn float_math_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let f1 = [
        "sqrt",
        "floor",
        "ceil",
        "round",
        "trunc",
        "exp",
        "log",
        "log2",
        "log10",
        "sin",
        "cos",
        "tan",
        "asin",
        "acos",
        "atan",
        "is-nan",
        "is-infinite",
        "is-finite",
    ];
    let mut lines = Vec::new();
    for f in f1 {
        for x in FLOAT_EDGES {
            lines.push(format!("({f} {x})"));
        }
    }
    same_results(&lines);
}

/// `powf` and `atan2` agree with the interpreter over pairs from the edge corpus.
#[test]
fn float_math2_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    for f in ["powf", "atan2"] {
        for x in FLOAT_EDGES {
            for y in ["0.0", "-0.0", "0.5", "2.0", "-1.0", "#inf", "#nan"] {
                lines.push(format!("({f} {x} {y})"));
            }
        }
    }
    same_results(&lines);
}

/// `string->float` reads the same values (correctly rounded, in the C locale) and rejects the
/// same text natively.
#[test]
fn string_to_float_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let lines: Vec<String> = [
        "3",
        "1e-3",
        "-0",
        "nan",
        "inf",
        "-inf",
        "1e999",
        "-1e999",
        "1e-400",
        "5e-324",
        "2.2250738585072011e-308",
        "2.4703282292062327e-324",
        "0.1",
        "007",
        "1E3",
        "2.5e+2",
        "9007199254740993",
        "1.00000000000000011102230246251565404236316680908203125",
        "",
        "+1",
        "1.",
        ".5",
        "1e",
        "1e+",
        " 1",
        "1 ",
        "NaN",
        "Inf",
        "-nan",
        "+inf",
        "0x10",
        "1_0",
        "--1",
        "1.2.3",
        "-",
        "1,5",
    ]
    .iter()
    .map(|s| format!("(string->float \"{s}\")"))
    .collect();
    same_results(&lines);
}

const INT_EDGES: [&str; 8] = [
    "0",
    "1",
    "-1",
    "5",
    "-8",
    "4611686018427387903",
    "-4611686018427387904",
    "12345",
];

/// The bitwise operations agree with the interpreter over the Int edge corpus (pairs for the
/// binary ones, shift amounts 0, 1, 61 and 62).
#[test]
fn bitwise_ops_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    for x in INT_EDGES {
        for f in ["bit-not", "bit-count"] {
            lines.push(format!("({f} {x})"));
        }
        for y in INT_EDGES {
            for f in ["bit-and", "bit-or", "bit-xor"] {
                lines.push(format!("({f} {x} {y})"));
            }
        }
        for k in ["0", "1", "61", "62"] {
            for f in ["shift-left", "shift-right", "shift-right-logical"] {
                lines.push(format!("({f} {k} {x})"));
            }
        }
    }
    same_results(&lines);
}

/// P1 F3: `/` and `%` agree with the interpreter over the Int edge corpus with every non-zero
/// divisor: negative operands, and `-2^62 / -1` (which wraps to -2^62).
#[test]
fn int_division_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    for x in INT_EDGES {
        for y in INT_EDGES.iter().filter(|y| **y != "0") {
            for f in ["/", "%"] {
                lines.push(format!("((fn (a b) ({f} a b)) {x} {y})"));
            }
        }
    }
    same_results(&lines);
}

/// P1 F3: Int `+ - *`, comparisons, `eq` and `not` agree with the interpreter over the Int edge
/// corpus, including the wrap at ±2^62, through a lambda so that nothing is constant-folded.
#[test]
fn int_arithmetic_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    for x in INT_EDGES {
        lines.push(format!("((fn (a) (not (< a 0))) {x})"));
        for y in INT_EDGES {
            for f in ["+", "-", "*", "<", "<=", ">", ">="] {
                lines.push(format!("((fn (a b) ({f} a b)) {x} {y})"));
            }
            lines.push(format!("((fn (a b) (eq (+ a 0) (+ b 0))) {x} {y})"));
        }
    }
    same_results(&lines);
}

/// P1: a polymorphic wrapper around `array-set!` or `eq`, called at both Int and String, has
/// arguments the scalars analysis can't call scalar (the join is unknown), so the scalar fast
/// paths (F3 icmp, F6 skipping the old element) must not fire inside it. Replacing a String
/// element twice checks the old one is still released and the new one kept.
#[test]
fn polymorphic_array_set_and_eq_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    same_output(
        "(def put (fn (a i v) (array-set! i v a)))\n\
         (def same (fn (x y) (eq x y)))\n\
         (def main (fn () (let ((ai (array-new 3 0)) (u1 (put ai 1 42)) (u2 (put ai 1 7)) \
           (as (array-new 2 \"a\")) (u3 (put as 0 (string-append \"hel\" \"lo\"))) \
           (u4 (put as 0 (string-append \"wor\" \"ld\"))) \
           (p1 (println (show (array-get 1 ai)))) (p2 (println (array-get 0 as))) \
           (p3 (println (array-get 1 as))) \
           (p4 (println (show (same 7 (array-get 1 ai))))) (p5 (println (show (same 1 2)))) \
           (p6 (println (show (same \"world\" (array-get 0 as))))) \
           (p7 (println (show (same \"a\" \"b\"))))) unit)))",
    );
}

/// A23: every NaN is one value to `eq`, `compare` and `hash` in both backends, ordered after
/// `#inf`; `-0.0` and `0.0` stay distinct.
#[test]
fn every_nan_is_one_value_in_both_backends() {
    if !have_clang() {
        return;
    }
    // On x86, `(/. 0.0 0.0)` is a negative NaN (0xFFF8…), so row `a` exercises the fix there.
    // Row `b` is a smoke test: subtraction passes the NaN through, so it compares identical bits
    // on arm64 and x86 alike. Distinct signs and payloads are covered by structural.rs's unit
    // tests and tests/rt/floats.c.
    let out = same_output(
        "(def main (fn () (let (\
         (a (println (show (eq (/. 0.0 0.0) #nan))))\
         (b (println (show (compare (/. 0.0 0.0) (-. 0.0 (/. 0.0 0.0))))))\
         (c (println (show (compare #nan #inf))))\
         (d (println (show (compare -0.0 0.0))))\
         (e (println (show (eq (hash (/. 0.0 0.0)) (hash #nan)))))\
         (f (println (show (eq (Some (sqrt -1.0)) (Some #nan)))))\
         (g (println (show (compare (Some #-inf) (Some (/. 0.0 0.0))))))\
         (h (println (show (<=. #nan #nan)))))\
         unit)))",
    );
    assert_eq!(out, "true\n0\n1\n-1\ntrue\ntrue\n-1\nfalse\n");
}

fn io_dir(name: &str) -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix(&format!("alang-io-{name}-"))
        .tempdir()
        .unwrap()
}

#[test]
fn read_file_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let tmp = io_dir("rf");
    let d = tmp.path();
    std::fs::write(d.join("ok.txt"), "héllo\n").unwrap();
    std::fs::write(d.join("bad.txt"), [0xff]).unwrap();
    let p = |f: &str| d.join(f).to_str().unwrap().to_string();
    let nul = "(string-append \"a\" (char->string (int->char 0)))";
    let cases = [
        format!("{:?}", p("ok.txt")),
        format!("{:?}", p("missing.txt")),
        format!("{:?}", p("bad.txt")),
        format!("{:?}", d.to_str().unwrap()),
        format!("{:?}", format!("{}/x", p("ok.txt"))),
        nul.to_string(),
    ];
    let binds: String = cases
        .iter()
        .enumerate()
        .map(|(i, c)| format!("(b{i} (println (show (read-file {c}))))"))
        .collect::<Vec<_>>()
        .join(" ");
    let src = format!("(def main (fn () (let ({binds}) unit)))");
    let out = same_output(&src);
    let enotdir = std::io::Error::from_raw_os_error(20).to_string();
    let want = format!(
        "(Ok \"héllo\\n\")\n(Err (NotFound))\n(Err (Other \"invalid utf-8\"))\n(Err (IsDirectory))\n\
         (Err (Other {enotdir:?}))\n(Err (Other \"file name contained an unexpected NUL byte\"))\n"
    );
    assert_eq!(out, want);
}

#[test]
fn write_file_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let tmp = io_dir("wf");
    let d = tmp.path();
    let f = d.join("out.txt").to_str().unwrap().to_string();
    let src = format!(
        "(def main (fn () (let ((a (println (show (write-file \"ab\" {f:?})))) \
         (b (println (show (append-file \"cd\" {f:?})))) (c (println (show (read-file {f:?})))) \
         (e (println (show (write-file \"\" {:?}))))) unit)))",
        d.to_str().unwrap()
    );
    let out = same_output(&src);
    assert_eq!(
        out,
        "(Ok unit)\n(Ok unit)\n(Ok \"abcd\")\n(Err (IsDirectory))\n"
    );
}

#[test]
fn read_file_bytes_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let tmp = io_dir("rfb");
    let d = tmp.path();
    std::fs::write(d.join("ok.txt"), "héllo\n").unwrap();
    std::fs::write(d.join("bad.txt"), [0xff, 0x00]).unwrap();
    std::fs::write(d.join("empty.txt"), "").unwrap();
    let p = |f: &str| d.join(f).to_str().unwrap().to_string();
    let nul = "(string-append \"a\" (char->string (int->char 0)))";
    let cases = [
        format!("{:?}", p("ok.txt")),
        format!("{:?}", p("missing.txt")),
        format!("{:?}", p("bad.txt")),
        format!("{:?}", p("empty.txt")),
        format!("{:?}", d.to_str().unwrap()),
        format!("{:?}", format!("{}/x", p("ok.txt"))),
        nul.to_string(),
    ];
    let binds: String = cases
        .iter()
        .enumerate()
        .map(|(i, c)| format!("(b{i} (println (show (read-file-bytes {c}))))"))
        .collect::<Vec<_>>()
        .join(" ");
    let src = format!("(def main (fn () (let ({binds}) unit)))");
    let out = same_output(&src);
    let enotdir = std::io::Error::from_raw_os_error(20).to_string();
    let want = format!(
        "(Ok #x\"68c3a96c6c6f0a\")\n(Err (NotFound))\n(Ok #x\"ff00\")\n(Ok #x\"\")\n(Err (IsDirectory))\n\
         (Err (Other {enotdir:?}))\n(Err (Other \"file name contained an unexpected NUL byte\"))\n"
    );
    assert_eq!(out, want);
}

#[test]
fn write_file_bytes_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let tmp = io_dir("wfb");
    let d = tmp.path();
    let f = d.join("out.bin").to_str().unwrap().to_string();
    let nul = "(string-append \"a\" (char->string (int->char 0)))";
    let src = format!(
        "(def main (fn () (let ((a (println (show (write-file-bytes #x\"00ff0a\" {f:?})))) \
         (b (println (show (read-file-bytes {f:?})))) (c (println (show (write-file-bytes #x\"61\" {f:?})))) \
         (g (println (show (read-file-bytes {f:?})))) \
         (e (println (show (write-file-bytes #x\"\" {:?})))) (n (println (show (write-file-bytes #x\"\" {nul}))))) unit)))",
        d.to_str().unwrap()
    );
    let out = same_output(&src);
    assert_eq!(
        out,
        "(Ok unit)\n(Ok #x\"00ff0a\")\n(Ok unit)\n(Ok #x\"61\")\n(Err (IsDirectory))\n\
         (Err (Other \"file name contained an unexpected NUL byte\"))\n"
    );
}

#[test]
fn list_dir_and_file_info_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let tmp = io_dir("ld");
    let d = tmp.path();
    std::fs::create_dir_all(d.join("sub")).unwrap();
    std::fs::write(d.join("z.txt"), "abc").unwrap();
    std::fs::write(d.join("A.txt"), "").unwrap();
    let p = d.to_str().unwrap();
    let z = d.join("z.txt").to_str().unwrap().to_string();
    let src = format!(
        "(def main (fn () (let ((a (println (show (list-dir {p:?})))) \
         (b (println (show (match (file-info {z:?}) ((Ok (FileInfo n dir _)) (Pair n dir)) ((Err e) (Pair -1 false)))))) \
         (c (println (show (list-dir {z:?})))) (e (println (show (file-info \"/nonexistent/x\"))))) unit)))"
    );
    let out = same_output(&src);
    let enotdir = std::io::Error::from_raw_os_error(20).to_string();
    let want = format!(
        "(Ok (array \"A.txt\" \"sub\" \"z.txt\"))\n(Pair 3 false)\n(Err (Other {enotdir:?}))\n(Err (NotFound))\n"
    );
    assert_eq!(out, want);
}

#[test]
fn file_info_mtime_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    use std::time::{Duration, UNIX_EPOCH};
    let tmp = io_dir("mt");
    let d = tmp.path();
    let set = |name: &str, t: std::time::SystemTime| -> Option<String> {
        let path = d.join(name);
        let f = std::fs::File::create(&path).ok()?;
        f.set_modified(t).ok()?;
        Some(path.to_str().unwrap().to_string())
    };
    let mut cases = vec![(
        set(
            "post",
            UNIX_EPOCH + Duration::from_millis(1_700_000_000_123),
        )
        .unwrap(),
        "(Ok (FileInfo 0 false 1700000000123))",
    )];
    // 1.3005 s before the epoch truncates toward zero to -1300 ms; some filesystems refuse it.
    let pre = UNIX_EPOCH - Duration::from_micros(1_300_500);
    if let Some(p) = set("pre", pre)
        && std::fs::metadata(&p).and_then(|m| m.modified()).ok() == Some(pre)
    {
        cases.push((p, "(Ok (FileInfo 0 false -1300))"));
    }
    let binds: String = cases
        .iter()
        .enumerate()
        .map(|(i, (p, _))| format!("(b{i} (println (show (file-info {p:?}))))"))
        .collect::<Vec<_>>()
        .join(" ");
    let out = same_output(&format!("(def main (fn () (let ({binds}) unit)))"));
    let want: String = cases.iter().map(|(_, w)| format!("{w}\n")).collect();
    assert_eq!(out, want);
}

fn native_stdin(c: &Codebase, input: &str) -> (String, String, i32) {
    use std::io::Write;
    let d = tempfile::Builder::new()
        .prefix("alang-diff-")
        .tempdir()
        .unwrap();
    let out = d.path().join("prog");
    build(c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let mut child = Command::new(&out)
        .current_dir(interp_dir())
        .env("ALANG_CHECK_LEAKS", "1")
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let o = child.wait_with_output().unwrap();
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
        o.status.code().unwrap_or(-1),
    )
}

#[test]
fn console_io_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let src = "(def echo (fn (n) (match (read-line) \
        ((None) (eprintln (string-append \"lines: \" (show n)))) \
        ((Some l) (let ((u (println (string-append \"> \" l)))) (echo (+ n 1)))))))\n\
        (def main (fn () (echo 0)))";
    let c = codebase(src);
    let mut io = CapturedIo::default();
    io.stdin
        .extend(["a".to_string(), "".to_string(), "é".to_string()]);
    let interp = alang_interp::eval_with(
        &c,
        "(main unit)",
        &Config::default(),
        &mut Default::default(),
        Some(&mut io),
    )
    .unwrap();
    assert_eq!(interp.outcome, EvalOutcome::Value("unit".into()));
    let (out, err, code) = native_stdin(&c, "a\n\né");
    assert_eq!((out.as_str(), code), (io.stdout.as_str(), 0));
    assert_eq!(err, io.stderr);
    assert_eq!(out, "> a\n> \n> é\n");
    assert_eq!(err, "lines: 3\n");
}

const ECHO_LEN: &str = "(def echo (fn (n) (match (read-line) \
    ((None) (eprintln (show n))) \
    ((Some l) (let ((u (println (show (string-length l))))) (echo (+ n 1)))))))\n\
    (def main (fn () (echo 0)))";

/// Runs `echo`-style programs on both backends with the same lines of stdin.
fn compare_lines(src: &str, lines: &[String], input: &str) -> (String, String) {
    let c = codebase(src);
    let mut io = CapturedIo::default();
    io.stdin.extend(lines.iter().cloned());
    alang_interp::eval_with(
        &c,
        "(main unit)",
        &Config::default(),
        &mut Default::default(),
        Some(&mut io),
    )
    .unwrap();
    let (out, err, code) = native_stdin(&c, input);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        (out.as_str(), err.as_str()),
        (io.stdout.as_str(), io.stderr.as_str())
    );
    (out, err)
}

#[test]
fn read_line_keeps_carriage_returns() {
    if !have_clang() {
        return;
    }
    let src = "(def echo (fn () (match (read-line) \
        ((None) unit) \
        ((Some l) (let ((u (println (show (string-length l))))) (echo))))))\n\
        (def main (fn () (echo)))";
    let lines = ["a\r".to_string(), "b\r".to_string()];
    let (out, _) = compare_lines(src, &lines, "a\r\nb\r\n");
    assert_eq!(out, "2\n2\n");
}

#[test]
fn read_line_handles_lines_longer_than_the_buffer() {
    if !have_clang() {
        return;
    }
    let long = "x".repeat(200_000);
    let input = format!("{long}\nshort");
    let (out, err) = compare_lines(ECHO_LEN, &[long, "short".into()], &input);
    assert_eq!(out, "200000\n5\n");
    assert_eq!(err, "2\n");
}

/// Invalid UTF-8 on stdin faults with the same code and message in both backends. The
/// interpreter's `CapturedIo` can't hold bytes, so a small `Io` reports the error the way
/// `ProcessIo` does.
#[test]
fn read_line_invalid_utf8_faults_alike() {
    if !have_clang() {
        return;
    }
    struct Bad;
    impl alang_interp::Io for Bad {
        fn print(&mut self, _: &str) {}
        fn eprint(&mut self, _: &str) {}
        fn read_line(&mut self) -> Result<Option<String>, String> {
            Err("stdin did not contain valid UTF-8".into())
        }
        fn args(&self) -> Vec<String> {
            Vec::new()
        }
    }
    let c = codebase("(def main (fn () (match (read-line) ((None) unit) ((Some l) unit))))");
    let ds = alang_interp::eval_with(
        &c,
        "(main unit)",
        &Config::default(),
        &mut Default::default(),
        Some(&mut Bad),
    )
    .unwrap_err();
    assert_eq!(ds[0].code, "eval.io");
    // The interpreter appends the definition and hash to the message.
    assert!(
        ds[0]
            .message
            .starts_with("cannot read stdin: stdin did not contain valid UTF-8"),
        "{}",
        ds[0].message
    );
    let mut child_in = Vec::from(&b"ok\xff\n"[..]);
    child_in.push(b'x');
    let d = tempfile::Builder::new()
        .prefix("alang-diff-")
        .tempdir()
        .unwrap();
    let out = d.path().join("prog");
    build(&c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    use std::io::Write;
    let mut child = Command::new(&out)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&child_in).unwrap();
    let o = child.wait_with_output().unwrap();
    let err = String::from_utf8_lossy(&o.stderr);
    assert_eq!(o.status.code(), Some(101), "{err}");
    assert!(err.starts_with("error[eval.io]"), "{err}");
    assert!(
        err.contains("cannot read stdin: stdin did not contain valid UTF-8"),
        "{err}"
    );
}

#[test]
fn time_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let out = same_output(
        "(def main (fn () (let ((a (now-ms)) (u (sleep 15)) (b (now-ms))) \
         (println (show (Pair (>= (- b a) 15) (> (wall-ms) 1700000000000)))))))",
    );
    assert_eq!(out, "(Pair true true)\n");
}

#[test]
fn environment_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let out = same_output(
        "(def main (fn () (let ((a (println (show (env-var \"PATH\")))) \
         (b (println (show (env-var \"ALANG_SURELY_UNSET_VAR\"))))) unit)))",
    );
    let first = match std::env::var("PATH") {
        Ok(p) => format!("(Some {p:?})"),
        Err(_) => "(None)".to_string(),
    };
    assert_eq!(out, format!("{first}\n(None)\n"));
}

/// The native corpus time (V7 H36): each original corpus program built once, then run 20 times
/// with `ALANG_THREADS=1` from the interpreter crate, after one untimed warm-up run. The total
/// build time is printed first (P4 spec §8). Run with
/// `cargo test --release -p alang-llvm --test differential -- --ignored --nocapture native_corpus_timing`.
#[test]
#[ignore]
fn native_corpus_timing() {
    if !have_clang() {
        return;
    }
    let dir = interp_dir().join("tests/corpus");
    let mut paths: Vec<_> = std::fs::read_dir(&dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "alang"))
        // The gate compares the pre-V7 programs only.
        .filter(|p| {
            !p.file_name()
                .is_some_and(|n| n.to_string_lossy().starts_with("handlers_"))
        })
        .collect();
    paths.sort();
    let d = tempfile::Builder::new()
        .prefix("alang-diff-timing-")
        .tempdir()
        .unwrap();
    let mut bins = Vec::new();
    let started = std::time::Instant::now();
    for p in &paths {
        let c = codebase(&std::fs::read_to_string(p).unwrap());
        let out = d.path().join(p.file_stem().unwrap());
        build(&c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
        bins.push((p.clone(), out));
    }
    println!(
        "{:>10.1} ms  native corpus build total",
        started.elapsed().as_secs_f64() * 1000.0
    );
    let run = |bin: &Path| {
        let o = Command::new(bin)
            .current_dir(interp_dir())
            .env("ALANG_THREADS", "1")
            .output()
            .unwrap();
        assert!(o.status.success(), "{}", bin.display());
    };
    for (_, bin) in &bins {
        run(bin);
    }
    let mut total = std::time::Duration::ZERO;
    for (p, bin) in &bins {
        let start = std::time::Instant::now();
        for _ in 0..20 {
            run(bin);
        }
        let t = start.elapsed();
        total += t;
        println!("{:>10.1} ms  {}", t.as_secs_f64() * 1000.0, p.display());
    }
    println!(
        "{:>10.1} ms  native corpus total (20 runs each)",
        total.as_secs_f64() * 1000.0
    );
}

/// The benchmark kernels (tests/bench; P1's, plus P4's chars and polyarr): (name, kernel, the
/// timed `main`'s expression, what it prints, a small expression the interpreter runs quickly).
const BENCHES: [(&str, &str, &str, &str, &str); 5] = [
    (
        "loop",
        include_str!("bench/loop.alang"),
        "(go 0 300000000 1000003 0)",
        "149969006501250",
        "(go 0 20000 1003 0)",
    ),
    (
        "sieve",
        include_str!("bench/sieve.alang"),
        "(sieve 50000000)",
        "3001134",
        "(sieve 20000)",
    ),
    (
        "conc",
        include_str!("bench/conc.alang"),
        "(par-count 3000000)",
        "216816",
        "(par-count 5000)",
    ),
    (
        "chars",
        include_str!("bench/chars.alang"),
        "(chars 20000000)",
        "2190000060",
        "(chars 2000)",
    ),
    (
        "polyarr",
        include_str!("bench/polyarr.alang"),
        "(polyarr 10000000)",
        "33333328",
        "(polyarr 2000)",
    ),
];

/// A `main` printing `expr`.
fn bench_main(expr: &str) -> String {
    format!("(def main (fn () (println (show {expr}))))")
}

/// The benchmark kernels, at small sizes, print what the interpreter prints, natively and
/// without leaks.
#[test]
fn bench_kernels_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    for (_, src, _, _, small) in BENCHES {
        same_output(&format!("{src}\n{}", bench_main(small)));
    }
}

/// The benchmarks (P1 spec "Benchmarks", P4 spec §8): each kernel is built once with its
/// full-size `main` and run once untimed. The best of 3 wall-clock runs is then printed, with the
/// max RSS of one more run. It never fails on time; the C baselines are in the P1 findings doc.
/// Run with
/// `cargo test --release -p alang-llvm --test differential -- --ignored --nocapture native_bench_timing`.
#[test]
#[ignore]
fn native_bench_timing() {
    if !have_clang() {
        return;
    }
    let d = tempfile::Builder::new()
        .prefix("alang-diff-bench-")
        .tempdir()
        .unwrap();
    for (name, src, big, want, _) in BENCHES {
        let c = codebase(&format!("{src}\n{}", bench_main(big)));
        let out = d.path().join(name);
        build(&c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
        let run = || {
            let o = Command::new(&out).output().unwrap();
            assert!(
                o.status.success(),
                "{name}: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            assert_eq!(
                String::from_utf8_lossy(&o.stdout),
                format!("{want}\n"),
                "{name}"
            );
        };
        run();
        let best = (0..3)
            .map(|_| {
                let t = std::time::Instant::now();
                run();
                t.elapsed()
            })
            .min()
            .unwrap();
        println!(
            "{:>10.1} ms  {:>8} MB max RSS  {name} (best of 3)",
            best.as_secs_f64() * 1000.0,
            max_rss_bytes(&out).map_or("n/a".to_string(), |b| format!("{:.1}", b as f64 / 1e6))
        );
    }
}

/// The max RSS of one run of `bin`, in bytes, from `/usr/bin/time` (`-l` on macOS, bytes; `-v`
/// elsewhere, kbytes), or `None` when `/usr/bin/time` can't be run.
fn max_rss_bytes(bin: &Path) -> Option<u64> {
    let (flag, key, scale) = if cfg!(target_os = "macos") {
        ("-l", "maximum resident set size", 1)
    } else {
        ("-v", "Maximum resident set size (kbytes):", 1024)
    };
    let o = Command::new("/usr/bin/time")
        .arg(flag)
        .arg(bin)
        .output()
        .ok()?;
    assert!(o.status.success(), "{}", bin.display());
    let err = String::from_utf8_lossy(&o.stderr);
    let line = err
        .lines()
        .find(|l| l.contains(key))
        .unwrap_or_else(|| panic!("no max RSS in: {err}"));
    let n: u64 = line
        .replace(key, "")
        .trim()
        .parse()
        .unwrap_or_else(|_| panic!("bad max RSS line: {line}"));
    Some(n * scale)
}

/// Four native seeds are not all equal. Native only: the values can't match the interpreter's.
#[test]
fn random_seed_varies_natively() {
    if !have_clang() {
        return;
    }
    let c = codebase(
        "(def main (fn () (let ((a (random-seed)) (b (random-seed)) (c (random-seed)) (d (random-seed)))\n\
         (println (show (if (eq a b) (if (eq b c) (eq c d) false) false))))))",
    );
    assert_eq!(native(&c, &[]), ("false\n".into(), String::new(), 0));
}

const BYTES_EDGES: [&str; 7] = [
    "#x\"\"",
    "#x\"00\"",
    "#x\"0000\"",
    "#x\"7f\"",
    "#x\"80\"",
    "#x\"ff\"",
    "#x\"61\"",
];

/// Bytes literals agree with the interpreter under `show`, `hash`, `eq`, `compare` (all pairs:
/// unsigned bytes, a prefix first) and literal patterns.
#[test]
fn bytes_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines: Vec<String> = BYTES_EDGES.iter().map(|x| x.to_string()).collect();
    lines.push("(hash \"a\")".into());
    // Bytes literal patterns, natively compiled to an equality test.
    for x in BYTES_EDGES {
        lines.push(format!(
            "(match {x} (#x\"00\" 1) (#x\"0000\" 2) (#x\"\" 3) (_ 4))"
        ));
    }
    for x in BYTES_EDGES {
        for y in BYTES_EDGES {
            lines.push(format!("(eq {x} {y})"));
            lines.push(format!("(compare {x} {y})"));
        }
    }
    same_results(&lines);
}

/// The Bytes edge corpus for the builtins. The first eight (`APPEND_EDGES`, appended pairwise)
/// are empty, a NUL, a lone high byte, two-byte UTF-8, a cut-off sequence, a surrogate, past
/// U+10FFFF, and a mixed run. The rest widen the UTF-8 cases for `bytes->string`: overlong
/// two- and three-byte encodings, a stray continuation byte, F5 and F8 leads, cut-off three- and
/// four-byte sequences, and the valid boundaries U+FFFF and U+10FFFF.
const BYTES_BUILTIN_EDGES: [&str; 17] = [
    "#x\"\"",
    "#x\"00\"",
    "#x\"ff\"",
    "#x\"c3a9\"",
    "#x\"c3\"",
    "#x\"eda080\"",
    "#x\"f4908080\"",
    "#x\"00ff10\"",
    "#x\"c0af\"",
    "#x\"e080af\"",
    "#x\"80\"",
    "#x\"f5808080\"",
    "#x\"f8\"",
    "#x\"e282\"",
    "#x\"f09f98\"",
    "#x\"efbfbf\"",
    "#x\"f48fbfbf\"",
];

/// The corpus prefix appended pairwise (all pairs of the whole corpus would triple the run).
const APPEND_EDGES: usize = 8;

/// Every Bytes builtin agrees with the interpreter over the edge corpus: every index, every
/// range, every pair of the first `APPEND_EDGES` appended, `bytes->string` on each, and the
/// array round trip.
#[test]
fn bytes_builtins_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    for x in BYTES_BUILTIN_EDGES {
        let n = (x.len() - 4) / 2;
        lines.push(format!("(bytes-length {x})"));
        lines.push(format!("(bytes->string {x})"));
        lines.push(format!("(bytes-to-array {x})"));
        lines.push(format!("(bytes-from-array (bytes-to-array {x}))"));
        for k in 0..n {
            lines.push(format!("(bytes-get {k} {x})"));
        }
        for i in 0..=n {
            for j in i..=n {
                lines.push(format!("(bytes-slice {i} {j} {x})"));
            }
        }
    }
    for x in &BYTES_BUILTIN_EDGES[..APPEND_EDGES] {
        for y in &BYTES_BUILTIN_EDGES[..APPEND_EDGES] {
            lines.push(format!("(bytes-append {x} {y})"));
        }
    }
    for s in ["", "a", "é", "日本", "😀", "a\\nb"] {
        lines.push(format!("(string->bytes \"{s}\")"));
        lines.push(format!("(bytes->string (string->bytes \"{s}\"))"));
    }
    lines.push("(bytes-from-array (array-new 2 255))".into());
    lines.push("(bytes-from-array (array-new 0 255))".into());
    // A sequence cut across an append joins up: `(Some "€")`, then one that stays invalid.
    lines.push(r#"(bytes->string (bytes-append #x"e282" #x"ac"))"#.into());
    lines.push(r#"(bytes->string (bytes-append #x"f09f98" #x"41"))"#.into());
    same_results(&lines);
}

/// Bytes are sendable (through a channel and into a task) and are refcounted like any heap
/// value when held in a constructor field and an array (the leak check runs on every test).
#[test]
fn bytes_are_sendable_heap_values() {
    if !have_clang() {
        return;
    }
    let out = same_output(
        "(data (Box a) (Box a))\n\
         (def main (fn () (let (\
           (b #x\"00ff\")\
           (c (chan 1))\
           (u (send b c))\
           (r (scope (fn (s) (await (spawn (fn () (recv c)) s)))))\
           (t (scope (fn (s) (await (spawn (fn () (Box b)) s)))))\
           (a (array-new 3 b))\
           (v (println (show r)))\
           (w (println (show t)))\
           (x (println (show (array-get 2 a))))\
           (y (println (show (eq (Box #x\"00ff\") t)))))\
           unit)))",
    );
    assert_eq!(
        out,
        "(Some #x\"00ff\")\n(Box #x\"00ff\")\n#x\"00ff\"\ntrue\n"
    );
}

/// `(cyc)`: a Ref holding a Cell that holds the Ref. `(acyc)`: an Array holding a Node that holds
/// the Array.
const CYCLE_DEFS: &str = "(data Cell (Cell (Ref (Option Cell))))\n\
    (def cyc (fn () (let ((r (ref (None)))) (do (ref-set! (Some (Cell r)) r) r))))\n\
    (data T (Leaf) (Node (Array T)))\n\
    (def acyc (fn () (let ((a (array-new 1 (Leaf)))) (do (array-set! 0 (Node a) a) a))))";

/// `native`, failing after 120 s (a walk that misses a cycle runs forever), with the leak check
/// when `leaks`. A cycle left behind by a fault is a leak under reference counting.
fn native_bounded(c: &Codebase, leaks: bool) -> (String, String, i32) {
    let d = tempfile::Builder::new()
        .prefix("alang-diff-")
        .tempdir()
        .unwrap();
    let out = d.path().join("prog");
    build(c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let mut cmd = Command::new(&out);
    if leaks {
        cmd.env("ALANG_CHECK_LEAKS", "1");
    }
    let mut child = cmd
        .current_dir(interp_dir())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let start = std::time::Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > std::time::Duration::from_secs(120) {
            let _ = child.kill();
            let _ = child.wait();
            panic!("the program ran for over 120 s");
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let o = child.wait_with_output().unwrap();
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
        o.status.code().unwrap_or(-1),
    )
}

#[test]
fn cycles_show_the_same_in_both_backends() {
    if !have_clang() {
        return;
    }
    // The cycles are broken before main returns, so the leak check still holds.
    let c = codebase(&format!(
        "{CYCLE_DEFS}\n(def main (fn () (let ((r (cyc)) (a (acyc)) (x (array-new 1 0))) \
         (do (println (show r)) (println (show a)) (println (show (array-new 2 x))) \
         (println (show (eq r r))) (println (show (compare a a))) \
         (ref-set! (None) r) (array-set! 0 (Leaf) a)))))"
    ));
    let want = "(ref (Some (Cell <cycle>)))\n(array (Node <cycle>))\n(array (array 0) (array 0))\ntrue\n0\n";
    let interp = eval(&c, "(main unit)", &Config::default()).unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(
        (interp.stdout.as_str(), interp.outcome),
        (want, EvalOutcome::Value("unit".into()))
    );
    assert_eq!(
        native_bounded(&c, true),
        (want.to_string(), String::new(), 0)
    );
}

/// `eq`, `compare` and `hash` fault on a cycle on either side, natively with the interpreter's
/// code and message.
#[test]
fn cycles_fault_the_same_in_both_backends() {
    if !have_clang() {
        return;
    }
    let config = Config {
        timeout: std::time::Duration::from_secs(300),
        ..Config::default()
    };
    for (expr, op) in [
        ("(eq (cyc) (cyc))", "eq"),
        ("(compare (cyc) (cyc))", "compare"),
        ("(hash (cyc))", "hash"),
        ("(hash (acyc))", "hash"),
        (
            "(eq (array-new 1 (Node (array-new 1 (Leaf)))) (acyc))",
            "eq",
        ),
        (
            "(compare (acyc) (array-new 1 (Node (array-new 1 (Leaf)))))",
            "compare",
        ),
    ] {
        let c = codebase(&format!(
            "{CYCLE_DEFS}\n(def main (fn () (let ((x {expr})) unit)))"
        ));
        let ds = eval(&c, "(main unit)", &config).unwrap_err();
        assert_eq!(ds[0].code, "eval.cyclic_value", "interpreter: {expr}");
        let message = format!("`{op}` reached a cyclic value: a Ref or Array that contains itself");
        assert!(
            ds[0].message.starts_with(&message),
            "interpreter: {:?}",
            ds[0].message
        );
        let (_, err, status) = native_bounded(&c, false);
        assert_eq!(status, 101, "{expr}: {err}");
        let want = format!("error[eval.cyclic_value]: {message} (in `main`)");
        assert_eq!(err.lines().next(), Some(want.as_str()), "{expr}: {err}");
    }
}

/// Paths deeper than the runtime's linear scan: a chain of 40 Refs shared three times side by
/// side is no cycle (each leave must take its Ref off the path), and a ring of 40 Refs is one.
#[test]
fn deep_paths_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let defs = "(data RL (RN) (RC Int (Ref RL)))\n\
        (def mkr (fn (n acc) (if (<= n 0) acc (mkr (- n 1) (RC n (ref acc))))))\n\
        (def ring (fn (n) (let ((r (ref (RN))) (xs (mkr n (RC 0 r)))) (do (ref-set! xs r) r))))";
    let c = codebase(&format!(
        "{defs}\n(def main (fn () (let ((c (mkr 40 (RN))) (a (array-new 3 c)) (r (ring 40))) \
         (do (println (show a)) (println (show (eq a (array-new 3 (mkr 40 (RN)))))) \
         (println (show (hash a))) (println (show r)) (ref-set! (RN) r)))))"
    ));
    let interp = eval(&c, "(main unit)", &Config::default()).unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(interp.outcome, EvalOutcome::Value("unit".into()));
    assert!(
        interp.stdout.contains("(RC 0 <cycle>)"),
        "{}",
        interp.stdout
    );
    assert_eq!(native_bounded(&c, true), (interp.stdout, String::new(), 0));
    for (expr, op) in [
        ("(eq (ring 40) (ring 40))", "eq"),
        ("(hash (ring 40))", "hash"),
    ] {
        let c = codebase(&format!(
            "{defs}\n(def main (fn () (let ((x {expr})) unit)))"
        ));
        let (_, err, status) = native_bounded(&c, false);
        assert_eq!(status, 101, "{expr}: {err}");
        assert!(
            err.starts_with(&format!(
                "error[eval.cyclic_value]: `{op}` reached a cyclic value"
            )),
            "{expr}: {err}"
        );
    }
}

/// `eq` on immediates in both backends. The nullary constructors of a canonical-via type compare
/// through the canonical function (both map to 0, so `A` equals `B`); those of a plain type
/// compare by identity. `same`'s parameters are polymorphic, so every row goes through
/// `rt_p_eq`.
#[test]
fn eq_on_immediates_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let out = same_output(
        "(def c-rep (fn (c) (match c ((A) 0) ((B) 0))))\n\
         (data C (canonical-via c-rep) (A) (B))\n\
         (data E (X) (Y))\n\
         (def same (fn (a b) (eq a b)))\n\
         (def main (fn () (let ((u1 (println (show (same (A) (B))))) \
           (u2 (println (show (same (X) (Y))))) (u3 (println (show (same (X) (X))))) \
           (u4 (println (show (same 3 3)))) (u5 (println (show (same #\\a #\\b)))) \
           (u6 (println (show (same true false)))) (u7 (println (show (same unit unit))))) unit)))",
    );
    assert_eq!(out, "true\nfalse\ntrue\ntrue\nfalse\nfalse\ntrue\n");
}

/// `eq` on nullary constructors in a program with no canonical-via type: `rt_p_eq`'s immediate
/// fast path compares them by identity, as the interpreter does.
#[test]
fn eq_on_nullary_ctors_without_canonical_via_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let out = same_output(
        "(data E (X) (Y))\n\
         (def same (fn (a b) (eq a b)))\n\
         (def main (fn () (let ((u1 (println (show (same (X) (Y))))) \
           (u2 (println (show (same (X) (X))))) (u3 (println (show (eq (X) (Y))))) \
           (u4 (println (show (eq (Y) (Y)))))) unit)))",
    );
    assert_eq!(out, "false\ntrue\nfalse\ntrue\n");
}

/// P1 F3: `eq` with only one scalar operand (the other an unknown parameter) is an icmp, and
/// agrees with the interpreter for Int, Char and Bool.
#[test]
fn eq_with_one_scalar_operand_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    for x in INT_EDGES {
        for y in INT_EDGES {
            lines.push(format!("((fn (a b) (eq (+ a 0) b)) {x} {y})"));
        }
    }
    lines.push("((fn (c) (eq (int->char 97) c)) #\\a)".into());
    lines.push("((fn (c) (eq (int->char 98) c)) #\\a)".into());
    lines.push("((fn (b) (eq (not b) false)) true)".into());
    lines.push("((fn (b) (eq (not b) false)) false)".into());
    same_results(&lines);
}

/// Copies of std.list's List and helpers and of std.array's polymorphic functions (this crate's
/// tests have no std): each works on an `(Array a)` without knowing it holds Bools.
const STD_ARRAY_DEFS: &str = "\
    (data (List a) (Nil) (Cons a (List a)))\n\
    (def map : (forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b)))) (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (let ((y (f x))) (Cons y (map f r)))))))\n\
    (def fold : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e b))) (fn (f acc xs) (match xs ((Nil) acc) ((Cons x r) (fold f (f acc x) r)))))\n\
    (def range : (-> Int Int (! [div] (List Int))) (fn (lo hi) (if (>= lo hi) (Nil) (Cons lo (range (+ lo 1) hi)))))\n\
    (assume-total range)\n\
    (def array-to-list : (forall (a) (-> (Array a) (! [st exn div] (List a)))) (fn (a) (map (fn (i) (array-get i a)) (range 0 (array-length a)))))\n\
    (def array-from-list : (forall (a) (-> (List a) (! [st exn] (Option (Array a))))) (fn (xs) (match xs \
      ((Nil) (None)) \
      ((Cons x r) (let ((a (array-new 1 x))) (let ((u (fold (fn (v y) (array-push! y a)) unit r))) (Some a)))))))\n\
    (def array-map : (forall (a b e) (-> (-> a (! e b)) (Array a) (! [st exn div | e] (Option (Array b))))) \
      (fn (f a) (array-from-list (map f (array-to-list a)))))\n\
    (def array-fold : (forall (a b e) (-> (-> b a (! e b)) b (Array a) (! [st exn div | e] b))) \
      (fn (f init a) (fold f init (array-to-list a))))\n\
    (def array-fill : (forall (a) (-> a (Array a) (! [st exn] Unit))) (fn (x a) (fold (fn (u i) (array-set! i x a)) unit (range 0 (array-length a)))))\n\
    (def pr (fn (x) (println (string-append (show x) (string-append \" \" (show (hash x)))))))\n";

/// P2: bit-packed `(Array Bool)` through the polymorphic std array functions and user functions
/// over `(Array a)`, at lengths around the byte and word boundaries, agrees with the interpreter
/// (show and hash of each result) and leaks nothing.
#[test]
fn packed_bool_arrays_through_polymorphic_code_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    same_output(&format!(
        "{STD_ARRAY_DEFS}\
         (def every-third (fn (a) (array-fold (fn (n i) (let ((u (array-set! i (eq 0 (% i 3)) a))) (+ n 1))) 0 \
           (match (array-from-list (range 0 (array-length a))) ((Some ix) ix) ((None) (array-new 0 0))))))\n\
         (def swap (fn (a i j) (let ((x (array-get i a)) (u (array-set! i (array-get j a) a))) (array-set! j x a))))\n\
         (def count (fn (a) (array-fold (fn (n b) (if b (+ n 1) n)) 0 a)))\n\
         (def main (fn () (do \
           (pr (map (fn (n) (let ((a (array-new n false)) (k (every-third a))) (Pair k a))) \
             (Cons 0 (Cons 1 (Cons 7 (Cons 8 (Cons 9 (Cons 63 (Cons 64 (Cons 65 (Nil)))))))))))\
           (pr (map (fn (n) (count (array-new n true))) (Cons 0 (Cons 8 (Cons 65 (Nil))))))\
           (pr (array-map (fn (b) (not b)) (array-new 10 true)))\
           (pr (array-map (fn (b) (if b 1 0)) (array-new 3 true)))\
           (pr (array-map (fn (n) (> n 1)) (array-new 3 2)))\
           (pr (array-from-list (Cons true (Cons false (Cons false (Cons true (Cons true (Cons false (Cons true (Cons false (Cons true (Nil))))))))))))\
           (pr (match (array-from-list (Cons false (Cons true (Nil)))) ((Some a) (array-to-list a)) ((None) (Nil))))\
           (let ((a (array-new 17 false))) (do (array-fill true a) (swap a 0 16) (array-set! 3 false a) (swap a 3 9) (pr a) \
             (array-fill false a) (pr (array-to-list a))))\
           (let ((a (array-new 4 1))) (do (array-fill 9 a) (swap a 0 1) (array-set! 2 (array-get 0 a) a) (pr a))))))"
    ));
}

/// P2: `array-push!` on a bit-packed `(Array Bool)` across the initial capacity (4) and the 8- and
/// 64-element boundaries, from an empty array and from non-empty ones, agrees with the
/// interpreter at each step.
#[test]
fn packed_bool_array_push_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    same_output(&format!(
        "{STD_ARRAY_DEFS}\
         (def grow (fn (a i n) (if (>= i n) unit (let ((u (array-push! (eq 1 (% i 3)) a)) \
           (v (if (< i 10) (pr a) (if (if (>= i 62) (<= i 66) false) (pr a) (if (eq i 129) (pr a) unit))))) (grow a (+ i 1) n)))))\n\
         (def main (fn () (let ((e (array-new 0 true)) (u (grow e 0 130)) (v (array-set! 64 true e)) (w (pr (array-get 64 e))) \
           (a (array-new 3 true)) (u2 (grow a 0 70)) (b (array-new 8 false)) (u3 (grow b 0 1)) (u4 (pr b)) \
           (c (array-new 64 true)) (u5 (array-push! false c)) (u6 (pr c))) unit)))"
    ));
}

/// P2: show, eq, compare and hash of bit-packed `(Array Bool)`s, alone, nested in arrays and held
/// in records and constructors, agree with the interpreter (hash values included).
#[test]
fn packed_bool_array_show_eq_compare_hash_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    let arrays = [
        "(array-new 0 true)",
        "(array-new 1 false)",
        "(array-new 3 true)",
        "(let ((a (array-new 3 true))) (do (array-set! 1 false a) a))",
        "(let ((a (array-new 9 false))) (do (array-set! 8 true a) a))",
        "(let ((a (array-new 3 true))) (do (array-push! false a) a))",
    ];
    for x in arrays {
        lines.push(x.to_string());
        lines.push(format!("(array-new 2 {x})"));
        lines.push(format!("(Pair {x} (Some (array-new 2 {x})))"));
        lines.push(format!("(Box {x})"));
        for y in arrays {
            lines.push(format!("(eq {x} {y})"));
            lines.push(format!("(compare {x} {y})"));
            lines.push(format!("(compare (array-new 1 {x}) (array-new 1 {y}))"));
            lines.push(format!("(eq (Box {x}) (Box {y}))"));
            lines.push(format!("(eq (hash {x}) (hash {y}))"));
        }
    }
    // same_results with a record type in scope
    for chunk in lines.chunks(100) {
        let body: Vec<String> = chunk
            .iter()
            .enumerate()
            .map(|(i, e)| {
                format!(
                    "(u{i} (let ((r {e})) (println (string-append \"{label} \" (string-append (show r) (string-append \" \" (show (hash r))))))))",
                    label = e.replace('"', "\\\"")
                )
            })
            .collect();
        same_output(&format!(
            "(data (Box a) (Box a))\n(def main (fn () (let ({}) unit)))",
            body.join(" ")
        ));
    }
}

/// P1 F6: arrays of Bools set through the scalar path, and of Strings through the counting one,
/// agree with the interpreter and leak nothing.
#[test]
fn array_set_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    same_output(
        "(def clear (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i false a))) (clear a (+ i 2))))))\n\
         (def name (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i (show i) a))) (name a (+ i 2))))))\n\
         (def main (fn () (let ((b (array-new 5 true)) (u (clear b 1)) (s (array-new 4 \"x\")) (v (name s 0)) \
           (w (println (show (Pair b s))))) unit)))",
    );
}

/// P2: the inline array-get and array-set! inside self-recursive loops (a count over a packed
/// `(Array Bool)`, a sum over an `(Array Int)`, fills of both) and nested gets on
/// `(Array (Array Bool))` and `(Array (Array Int))` agree with the interpreter and leak nothing.
#[test]
fn inline_array_access_in_loops_and_nested_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    same_output(
        "(def count-true (fn (a i n) (if (>= i (array-length a)) n (count-true a (+ i 1) (if (array-get i a) (+ n 1) n)))))\n\
         (def sum (fn (a i n) (if (>= i (array-length a)) n (sum a (+ i 1) (+ n (array-get i a))))))\n\
         (def fill-bool (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i (eq 0 (% i 3)) a))) (fill-bool a (+ i 1))))))\n\
         (def fill-int (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i (* i i) a))) (fill-int a (+ i 1))))))\n\
         (def count-rows (fn (m i n) (if (>= i (array-length m)) n (count-rows m (+ i 1) (count-true (array-get i m) 0 n)))))\n\
         (def main (fn () (let ((b (array-new 70 false)) (u1 (fill-bool b 0)) (p1 (println (show (count-true b 0 0)))) \
           (x (array-new 10 0)) (u2 (fill-int x 0)) (p2 (println (show (sum x 0 0)))) \
           (m (array-new 3 (array-new 9 true))) (u3 (array-set! 1 (array-new 5 false) m)) \
           (u4 (array-set! 2 true (array-get 1 m))) (p3 (println (show (array-get 2 (array-get 1 m))))) \
           (p4 (println (show (array-get 8 (array-get 0 m))))) (p5 (println (show (count-rows m 0 0)))) \
           (mi (array-new 2 (array-new 4 3))) (u5 (array-set! 0 (array-new 3 -1) mi)) \
           (u6 (array-set! 1 8 (array-get 0 mi))) (p6 (println (show (array-get 1 (array-get 0 mi))))) \
           (p7 (println (show (+ (array-get 3 (array-get 1 mi)) (sum (array-get 0 mi) 0 0))))) \
           (p8 (println (show (Pair b (Pair x (Pair m mi))))))) unit)))",
    );
}

/// P2: the inline array-get/array-set! bounds check inside a try region (a `catch-fault` body,
/// and under a user handler): packed, Int and String arrays at negative, `len` and huge indexes
/// give the interpreter's code and message, release what the frame holds (the leak check) and
/// leave the array as it was. P4: so does a packed `(Array Char)`. In-bounds Int and String
/// reads and writes through the inline paths agree too.
#[test]
fn inline_array_bounds_faults_in_try_regions_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    for (arr, val) in [
        ("(array-new 9 true)", "false"),
        ("(array-new 3 7)", "-2"),
        ("(array-new 3 \"s\")", "\"t\""),
        // P4: a packed (Array Char), at monomorphic Char sites and through get-in/set-in
        ("(array-new 3 #\\a)", "(int->char 1114111)"),
    ] {
        for i in [
            "-1",
            "-4611686018427387904",
            "(array-length a)",
            "9",
            "4611686018427387903",
        ] {
            // `h`, a String, is held across each site: the landing pad must release it.
            lines.push(format!(
                "(let ((a {arr}) (r (catch-fault (fn () (let ((h (show a)) (x (array-get {i} a))) (Pair h x)))))) (Pair r a))"
            ));
            lines.push(format!(
                "(let ((a {arr}) (r (catch-fault (fn () (let ((h (show a)) (u (array-set! {i} {val} a))) h))))) (Pair r a))"
            ));
            lines.push(format!(
                "(let ((a {arr}) (r (catch-fault (fn () (get-in a (Cons \"held\" (Nil)) {i}))))) (Pair r a))"
            ));
            lines.push(format!(
                "(let ((a {arr}) (r (catch-fault (fn () (set-in a (Cons \"held\" (Nil)) {i} {val}))))) (Pair r a))"
            ));
            lines.push(format!(
                "(let ((a {arr})) (handle (catch-fault (fn () (let ((k (ask))) (array-get (+ k {i}) a)))) (ask (k) (k 0))))"
            ));
            // P4: through a function value, the generic get-in/set-in (the flag switch) run,
            // under catch-fault and under a user handler.
            lines.push(format!(
                "(let ((a {arr}) (r (catch-fault (fn () (via3 get-in a (Cons \"held\" (Nil)) {i}))))) (Pair r a))"
            ));
            lines.push(format!(
                "(let ((a {arr}) (r (catch-fault (fn () (via4 set-in a (Cons \"held\" (Nil)) {i} {val}))))) (Pair r a))"
            ));
            lines.push(format!(
                "(let ((a {arr})) (handle (catch-fault (fn () (let ((k (ask))) (via3 get-in a (Cons \"held\" (Nil)) (+ k {i}))))) (ask (k) (k 0))))"
            ));
            lines.push(format!(
                "(let ((a {arr})) (handle (catch-fault (fn () (let ((k (ask))) (via4 set-in a (Cons \"held\" (Nil)) (+ k {i}) {val})))) (ask (k) (k 0))))"
            ));
        }
        lines.push(format!(
            "(let ((a {arr}) (u (array-set! 1 {val} a)) (x (array-get 1 a)) (y (array-get 0 a))) (Pair (Pair x y) a))"
        ));
        lines.push(format!(
            "(let ((a {arr}) (u (set-in a (Nil) 2 {val})) (v (set-in a (Nil) 0 (get-in a (Nil) 1)))) (Pair (get-in a (Nil) 2) a))"
        ));
        lines.push(format!(
            "(let ((a {arr}) (u (via4 set-in a (Nil) 2 {val})) (v (via4 set-in a (Nil) 0 (via3 get-in a (Nil) 1)))) (Pair (via3 get-in a (Nil) 2) a))"
        ));
    }
    for chunk in lines.chunks(100) {
        let body: Vec<String> = chunk
            .iter()
            .enumerate()
            .map(|(i, e)| {
                format!(
                    "(u{i} (let ((r {e})) (println (string-append \"{label} \" (show r)))))",
                    label = e.replace('\\', "\\\\").replace('"', "\\\"")
                )
            })
            .collect();
        same_output(&format!(
            "(data (List a) (Nil) (Cons a (List a)))\n\
             (effect Ask (ask : (-> Int)))\n\
             (def get-in (fn (a held i) (let ((x (array-get i a))) (match held ((Nil) x) ((Cons _ _) x)))))\n\
             (def set-in (fn (a held i v) (let ((u (array-set! i v a))) (match held ((Nil) u) ((Cons _ _) u)))))\n\
             (def via3 (fn (f a b c) (f a b c)))\n(def via4 (fn (f a b c d) (f a b c d)))\n\
             (def main (fn () (let ({}) unit)))",
            body.join(" ")
        ));
    }
}

/// P3: the same arrays reached by monomorphic sites (one layout, no flag check) and by polymorphic
/// ones (since P4, natively, direct `pget`/`pset` calls run their element-class clones and
/// calls through `vg`/`vs`, a function value, the generic flag branch): Bool, Int, Char and
/// String elements, gets and sets, in loops and across byte boundaries, agree with the
/// interpreter and leak nothing. Out-of-bounds at
/// monomorphic sites is covered by
/// `inline_array_bounds_faults_in_try_regions_match_the_interpreter`, whose direct
/// `array-get`/`array-set!` sites are monomorphic, its direct `get-in`/`set-in` calls run their
/// clones (P4) and its calls through `via3`/`via4` the generic flag switch.
#[test]
fn monomorphic_and_polymorphic_array_sites_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    same_output(
        "(def pget (fn (a i) (array-get i a)))\n(def pset (fn (a i x) (array-set! i x a)))\n\
         (def flip (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i (not (array-get i a)) a))) (flip a (+ i 3))))))\n\
         (def bump (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i (+ 1 (array-get i a)) a))) (bump a (+ i 1))))))\n\
         (def up (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i (int->char (- (char->int (array-get i a)) 32)) a))) (up a (+ i 1))))))\n\
         (def dup (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i (string-append (array-get i a) (array-get i a)) a))) (dup a (+ i 1))))))\n\
         (def vg (fn (f a i) (f a i)))\n(def vs (fn (f a i x) (f a i x)))\n\
         (def main (fn () (let ((b (array-new 19 false)) (u1 (flip b 0)) (u2 (pset b 9 true)) (p1 (println (show (Pair (pget b 3) b)))) \
           (g1 (vs pset b 10 (vg pget b 9))) (q1 (println (show (Pair (vg pget b 3) b)))) \
           (i (array-new 5 7)) (u3 (bump i 0)) (u4 (pset i 2 0)) (p2 (println (show (Pair (pget i 4) i)))) \
           (g2 (vs pset i 3 (vg pget i 2))) (q2 (println (show (Pair (vg pget i 4) i)))) \
           (c (array-new 3 #\\a)) (u5 (up c 0)) (u6 (pset c 1 #\\z)) (p3 (println (show c))) \
           (g3 (vs pset c 2 (vg pget c 1))) (q3 (println (show (Pair (vg pget c 0) c)))) \
           (s (array-new 3 \"x\")) (u7 (dup s 0)) (u8 (pset s 0 \"q\")) (p4 (println (show (Pair (pget s 1) s)))) \
           (g4 (vs pset s 2 (vg pget s 0))) (q4 (println (show (Pair (vg pget s 1) s))))) unit)))",
    );
}

/// The P4 helpers: `pget`/`pset` are explicitly polymorphic (natively, a direct call runs their
/// clone for the array's element class; a call through `vg`/`vs`, which take the function as a
/// value, runs the generic flag switch), `pr` prints `show` and `hash`.
const CHAR_ARRAY_DEFS: &str = "\
    (data (List a) (Nil) (Cons a (List a)))\n\
    (def pget : (forall (a) (-> (Array a) Int (! [st exn div] a))) (fn (a i) (array-get i a)))\n\
    (def pset : (forall (a) (-> (Array a) Int a (! [st exn] Unit))) (fn (a i x) (array-set! i x a)))\n\
    (def vg (fn (f a i) (f a i)))\n(def vs (fn (f a i x) (f a i x)))\n\
    (def pr (fn (x) (println (string-append (show x) (string-append \" \" (show (hash x)))))))\n";

/// P4: packed `(Array Char)` made by `array-new` at lengths around the initial capacity and the
/// 8- and 64-element boundaries, read and written at monomorphic Char sites and through
/// polymorphic functions on the same array, grown by `array-push!` from empty past 4, 8 and 64,
/// with high code points (U+10FFFF, U+00E9), agrees with the interpreter and leaks nothing.
#[test]
fn packed_char_arrays_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    same_output(&format!(
        "{CHAR_ARRAY_DEFS}\
         (def news (fn (ns) (match ns ((Nil) unit) ((Cons n r) (let ((a (array-new n #\\a)) (u (pr a)) \
           (v (if (> n 0) (pr (Pair (array-get (- n 1) a) (pget a 0))) unit))) (news r))))))\n\
         (def up (fn (a i) (if (>= i (array-length a)) unit (let ((u (array-set! i (int->char (+ 1 (char->int (array-get i a)))) a))) (up a (+ i 2))))))\n\
         (def pick (fn (i) (if (eq 0 (% i 5)) (int->char 1114111) (if (eq 1 (% i 5)) (int->char 233) (int->char (+ 97 (% i 26)))))))\n\
         (def grow (fn (a i n) (if (>= i n) unit (let ((u (array-push! (pick i) a)) \
           (v (if (< i 10) (pr a) (if (if (>= i 62) (<= i 66) false) (pr a) (if (eq i 129) (pr a) unit))))) (grow a (+ i 1) n)))))\n\
         (def check (fn (a i) (if (>= i (array-length a)) true (if (eq (array-get i a) (pick i)) (if (eq (pget a i) (pick i)) (check a (+ i 1)) false) false))))\n\
         (def main (fn () (let ((u0 (news (Cons 0 (Cons 1 (Cons 7 (Cons 8 (Cons 9 (Cons 64 (Cons 65 (Nil))))))))))\
           (c (array-new 9 #\\a)) (u1 (pset c 3 (int->char 1114111))) (u2 (array-set! 4 (int->char 233) c)) \
           (u3 (up c 0)) (u4 (pset c 8 (pget c 3))) (u5 (array-set! 0 (array-get 4 c) c)) \
           (p1 (pr (Pair (Pair (array-get 3 c) (pget c 4)) c))) \
           (b (array-new 3 true)) (i (array-new 3 5)) (s (array-new 2 \"s\")) \
           (p2 (pr (Pair (pget b 1) (Pair (pget i 2) (pget s 0))))) \
           (g1 (vs pset c 5 (vg pget c 3))) (q1 (pr (Pair (vg pget c 5) (Pair (vg pget b 1) (Pair (vg pget i 2) (vg pget s 0)))))) \
           (e (array-new 0 #\\a)) (u6 (grow e 0 130)) (p3 (pr (check e 0))) \
           (u7 (pset e 64 #\\Z)) (u8 (array-set! 65 (int->char 1114111) e)) (p4 (pr (Pair (pget e 65) (array-get 64 e)))) \
           (d (array-new 4 #\\q)) (u9 (grow d 0 70)) (p5 (pr (array-length d))) \
           (m (array-new 2 (array-new 3 #\\m))) (u10 (array-set! 1 (array-new 2 #\\n) m)) \
           (u11 (array-set! 0 (int->char 1114111) (array-get 1 m))) (u12 (pset (pget m 0) 2 #\\o)) \
           (p6 (pr (Pair (array-get 0 (array-get 1 m)) m)))) unit)))"
    ));
}

/// P4: show, eq, compare and hash of packed `(Array Char)`s, alone, nested in arrays and held in
/// records and constructors, agree with the interpreter (hash values included).
#[test]
fn packed_char_array_show_eq_compare_hash_match_the_interpreter() {
    if !have_clang() {
        return;
    }
    let mut lines = Vec::new();
    let arrays = [
        "(array-new 0 #\\a)",
        "(array-new 1 #\\a)",
        "(array-new 3 #\\z)",
        "(let ((a (array-new 3 #\\a))) (do (array-set! 1 (int->char 1114111) a) a))",
        "(let ((a (array-new 9 #\\b))) (do (array-set! 8 (int->char 233) a) a))",
        "(let ((a (array-new 3 #\\a))) (do (array-push! #\\a a) a))",
    ];
    for x in arrays {
        lines.push(x.to_string());
        lines.push(format!("(array-new 2 {x})"));
        lines.push(format!("(Pair {x} (Some (array-new 2 {x})))"));
        lines.push(format!("(Box {x})"));
        for y in arrays {
            lines.push(format!("(eq {x} {y})"));
            lines.push(format!("(compare {x} {y})"));
            lines.push(format!("(compare (array-new 1 {x}) (array-new 1 {y}))"));
            lines.push(format!("(eq (Box {x}) (Box {y}))"));
            lines.push(format!("(eq (hash {x}) (hash {y}))"));
        }
    }
    for chunk in lines.chunks(100) {
        let body: Vec<String> = chunk
            .iter()
            .enumerate()
            .map(|(i, e)| {
                format!(
                    "(u{i} (let ((r {e})) (println (string-append \"{label} \" (string-append (show r) (string-append \" \" (show (hash r))))))))",
                    label = e.replace('\\', "\\\\").replace('"', "\\\"")
                )
            })
            .collect();
        same_output(&format!(
            "(data (Box a) (Box a))\n(def main (fn () (let ({}) unit)))",
            body.join(" ")
        ));
    }
}

/// P4's user polymorphic array functions: `aget`/`aset`, an index fold `afold` (over a 2-argument
/// closure) and `afill`, each calling a polymorphic loop (transitive specialisation), an
/// unannotated self-recursive fold `ufold`, `pick` (whose site is in a lambda), `pair-at` over
/// two array type parameters, `sbi`/`sib`, splice definitions calling it at swapped classes, and
/// `via`/`via-set`, which take a polymorphic function as a value (so its generic version runs).
/// A splice definition cannot itself be polymorphic: its body is no value, so the value
/// restriction refuses a polymorphic type, annotated or inferred.
const POLY_ARRAY_DEFS: &str = "\
    (data (List a) (Nil) (Cons a (List a)))\n\
    (def lmap : (forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b)))) (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (let ((y (f x))) (Cons y (lmap f r)))))))\n\
    (def aget : (forall (a) (-> (Array a) Int (! [st exn div] a))) (fn (a i) (array-get i a)))\n\
    (def aset : (forall (a) (-> (Array a) Int a (! [st exn] Unit))) (fn (a i x) (array-set! i x a)))\n\
    (def afold-from : (forall (a b e) (-> (-> b a (! e b)) b (Array a) Int (! [st exn div | e] b))) \
      (fn (f acc a i) (if (>= i (array-length a)) acc (afold-from f (f acc (array-get i a)) a (+ i 1)))))\n\
    (def afold : (forall (a b e) (-> (-> b a (! e b)) b (Array a) (! [st exn div | e] b))) (fn (f acc a) (afold-from f acc a 0)))\n\
    (def afill-from : (forall (a) (-> a (Array a) Int (! [st exn div] Unit))) \
      (fn (x a i) (if (>= i (array-length a)) unit (let ((u (array-set! i x a))) (afill-from x a (+ i 1))))))\n\
    (def afill : (forall (a) (-> a (Array a) (! [st exn div] Unit))) (fn (x a) (afill-from x a 0)))\n\
    (def ufold (fn (f acc a i) (if (>= i (array-length a)) acc (ufold f (f acc (array-get i a)) a (+ i 1)))))\n\
    (def pick : (forall (a) (-> (Array a) (List Int) (! [st exn div] (List a)))) (fn (a is) (lmap (fn (i) (array-get i a)) is)))\n\
    (def pair-at : (forall (a b) (-> (Array a) (Array b) Int (! [st exn div] (Pair a b)))) (fn (x y i) (Pair (array-get i x) (array-get i y))))\n\
    (def sbi : (-> (Array Bool) (Array Int) Int (! [st exn div] (Pair Bool Int))) (splice (quote (fn (x y i) (pair-at x y i)))))\n\
    (def sib : (-> (Array Int) (Array Bool) Int (! [st exn div] (Pair Int Bool))) (splice (quote (fn (x y i) (pair-at x y i)))))\n\
    (def via (fn (f a i) (f a i)))\n\
    (def via-set (fn (f a i x) (f a i x)))\n\
    (def pr (fn (x) (println (string-append (show x) (string-append \" \" (show (hash x)))))))\n";

/// P4: native builds clone polymorphic array code per element class. User polymorphic functions
/// on arrays of Bool, Int, Char, String, (Array Bool), (Option Int) and Unit, where the same array
/// is touched by monomorphic sites, by a clone and by the generic function (through `via`); a
/// polymorphic function calling another; an unannotated self-recursive fold; a two-parameter
/// function at 16 class combinations (past the cap of 8); splice definitions whose expanded
/// bodies call it at swapped classes; and out of bounds inside clones (also in a lambda of one)
/// and in the generic functions under `catch-fault` all agree with the interpreter and leak
/// nothing.
#[test]
fn polymorphic_array_code_matches_the_interpreter() {
    if !have_clang() {
        return;
    }
    let elems = [
        ("(array-new 5 false)", "true", "false"),
        ("(array-new 5 7)", "-3", "0"),
        ("(array-new 5 #\\a)", "(int->char 1114111)", "#\\z"),
        (
            "(array-new 5 \"s\")",
            "(string-append \"t\" \"u\")",
            "\"x\"",
        ),
        (
            "(array-new 5 (array-new 9 true))",
            "(array-new 2 false)",
            "(array-new 1 true)",
        ),
        ("(array-new 5 (Some 1))", "(None)", "(Some 9)"),
        ("(array-new 5 unit)", "unit", "unit"),
    ];
    let mut lines = Vec::new();
    for (arr, v, x) in elems {
        lines.push(format!(
            "(let ((a {arr}) (u1 (aset a 1 {v})) (u2 (array-set! 2 (aget a 1) a)) \
               (u3 (via-set aset a 3 (array-get 2 a))) (u4 (aset a 4 (via aget a 0))) \
               (n (afold (fn (k y) (+ k 1)) 0 a)) (l (afold (fn (acc y) (Cons y acc)) (Nil) a)) \
               (m (ufold (fn (acc y) (Cons y acc)) (Nil) a 0)) (g (via aget a 3)) \
               (r1 (catch-fault (fn () (aget a 5)))) (r2 (catch-fault (fn () (aset a -1 {v})))) \
               (r3 (catch-fault (fn () (pick a (Cons 0 (Cons 9 (Nil))))))) \
               (r4 (catch-fault (fn () (afold (fn (k y) (+ k (array-length (array-new (- 0 k) 0)))) 1 a)))) \
               (r5 (catch-fault (fn () (via aget a 7)))) (r6 (catch-fault (fn () (via-set aset a 5 {v}))))) \
             (do (pr (Pair a (Pair l (Pair m (Pair n g))))) (println (show (Pair r1 (Pair r2 (Pair r3 r4))))) \
               (println (show (Pair r5 r6))) \
               (pr (pick a (Cons 4 (Cons 1 (Nil))))) (afill {x} a) (pr a) (pr (array-get 0 a))))"
        ));
    }
    let arrays = [
        "(array-new 3 true)",
        "(array-new 3 5)",
        "(array-new 3 #\\c)",
        "(array-new 3 \"q\")",
    ];
    for x in arrays {
        for y in arrays {
            lines.push(format!(
                "(let ((x {x}) (y {y}) (u (aset x 2 (aget x 0)))) (pr (Pair (pair-at x y 2) (pair-at y x 1))))"
            ));
        }
    }
    lines.push(
        "(let ((b (array-new 9 true)) (i (array-new 9 -1)) (u (array-set! 8 false b))) \
           (pr (Pair (sbi b i 8) (Pair (sib i b 8) (sbi b i 0)))))"
            .into(),
    );
    let body: Vec<String> = lines
        .iter()
        .enumerate()
        .map(|(i, e)| format!("(u{i} {e})"))
        .collect();
    same_output(&format!(
        "{POLY_ARRAY_DEFS}(def main (fn () (let ({}) unit)))",
        body.join(" ")
    ));
}

/// P4: an uncaught out-of-bounds fault inside a clone, in the clone's own body and in a lambda
/// of it, is reported natively with the interpreter's code, message and definition name (a
/// clone keeps its definition's name; its lambdas' function names never appear).
#[test]
fn out_of_bounds_in_a_clone_faults_like_the_interpreter() {
    if !have_clang() {
        return;
    }
    for call in [
        "(aget (array-new 3 true) 3)",
        "(aset (array-new 3 #\\a) -1 #\\b)",
        "(pick (array-new 2 7) (Cons 1 (Cons 2 (Nil))))",
        "(afold (fn (k y) (+ k 1)) 0 (array-new 2 \"s\"))",
    ] {
        // `y` never runs (`x` faults first): it is there only so the build has a Bool clone of
        // `pick` besides the clone `x` calls.
        let src = format!(
            "{POLY_ARRAY_DEFS}(def main (fn () (let ((x {call}) (y (pick (array-new 1 false) (Cons 5 (Nil))))) unit)))"
        );
        let c = codebase(&src);
        let ds = eval(&c, "(main unit)", &Config::default()).unwrap_err();
        let (_, err, status) = native(&c, &[]);
        assert_eq!(status, 101, "{call}: {err}");
        let (message, at) = ds[0]
            .message
            .split_once(" (in `")
            .unwrap_or_else(|| panic!("{call}: no location in {:?}", ds[0].message));
        let def = at.split('`').next().unwrap();
        let want = format!("error[{}]: {message} (in `{def}`)", ds[0].code);
        assert_eq!(err.lines().next(), Some(want.as_str()), "{call}\n{err}");
        assert!(!err.contains("/fn"), "{call}\n{err}");
    }
}
