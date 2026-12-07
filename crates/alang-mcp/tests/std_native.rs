//! std.random and std.json give the same output natively and in the interpreter (N5a spec §5,
//! plan Task 11): each test's `main` prints one value per line, and the native binary (run with
//! `ALANG_CHECK_LEAKS=1`) must print exactly what the interpreter prints, with no stderr and
//! exit 0. Skipped, with a warning, when clang is missing (as alang-llvm's differential tests
//! are).

use std::process::Command;
use std::time::{Duration, Instant};

use alang_interp::{Config, EvalOutcome, eval};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

/// A fresh image with the embedded std installed, plus `defs`.
fn image(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    c
}

fn big_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(alang_mcp::worker::STACK)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap_or_else(|p| std::panic::resume_unwind(p))
}

/// `[x, …]` as an alang list expression.
fn list(items: &[String]) -> String {
    items
        .iter()
        .rev()
        .fold("(Nil)".to_string(), |acc, x| format!("(Cons {x} {acc})"))
}

/// About `WINDOW` bytes of `out` on each side of byte `at`, lossily decoded.
fn window(out: &[u8], at: usize) -> String {
    const WINDOW: usize = 100;
    let lo = at.saturating_sub(WINDOW);
    let hi = (at + WINDOW).min(out.len());
    String::from_utf8_lossy(&out[lo.min(hi)..hi]).into_owned()
}

/// Panics with where `native` and `interp` first differ (a byte offset, its line, and a window
/// around it in each), when they differ at all.
fn assert_same(name: &str, native: &[u8], interp: &[u8]) {
    if native == interp {
        return;
    }
    let at = native
        .iter()
        .zip(interp)
        .position(|(a, b)| a != b)
        .unwrap_or(native.len().min(interp.len()));
    let line = interp[..at.min(interp.len())]
        .iter()
        .filter(|&&b| b == b'\n')
        .count()
        + 1;
    panic!(
        "{name}: outputs differ at byte {at} (line {line}; native {} bytes, interpreter {}):\n  \
         native: {:?}\n  interp: {:?}",
        native.len(),
        interp.len(),
        window(native, at),
        window(interp, at)
    );
}

/// Runs `(t.main unit)` in both backends and asserts the same stdout, exit 0 and no stderr.
/// Returns the output, or `None` (with a warning) when clang is missing.
fn same_output(name: &str, src: &str) -> Option<String> {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping {name}");
        return None;
    }
    let started = Instant::now();
    let defs = src.to_string();
    let interp = big_stack(move || {
        let c = image(&defs);
        let cfg = Config {
            max_steps: 1_000_000_000,
            timeout: Duration::from_secs(120),
            max_stdout: 64 << 20,
            check_leaks: true,
            ..Config::default()
        };
        eval(&c, "(t.main unit)", &cfg).unwrap_or_else(|ds| panic!("{ds:#?}"))
    });
    assert_eq!(interp.outcome, EvalOutcome::Value("unit".into()), "{name}");
    assert_eq!(interp.stderr, "", "{name}: interpreter stderr");
    let interp_time = started.elapsed();

    let started = Instant::now();
    let dir = tempfile::Builder::new()
        .prefix("alang-std-native-")
        .tempdir()
        .unwrap();
    let out = dir.path().join("prog");
    alang_llvm::build(&image(src), "t.main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let build_time = started.elapsed();
    let started = Instant::now();
    let o = Command::new(&out)
        .env("ALANG_CHECK_LEAKS", "1")
        .output()
        .unwrap();
    let run_time = started.elapsed();
    drop(dir);
    eprintln!(
        "{name}: interpreter {interp_time:?}, native build {build_time:?}, native run {run_time:?}, {} bytes",
        o.stdout.len()
    );
    let native = String::from_utf8_lossy(&o.stdout).into_owned();
    // On a crash or a stray message: where native output stopped, against the interpreter's.
    let lines: Vec<&str> = native.lines().collect();
    let ctx = format!(
        "{name}: native printed {} lines (interpreter {}), ending with:\n{}",
        lines.len(),
        interp.stdout.lines().count(),
        lines[lines.len().saturating_sub(5)..]
            .iter()
            .map(|l| format!("  {:?}\n", l.chars().take(200).collect::<String>()))
            .collect::<String>()
    );
    assert_eq!(
        String::from_utf8_lossy(&o.stderr),
        "",
        "native stderr; {ctx}"
    );
    assert_eq!(o.status.code(), Some(0), "native exit status; {ctx}");
    assert_same(name, &o.stdout, interp.stdout.as_bytes());
    Some(native)
}

/// Shared by both programs: print each string of a list on its own line.
const SAY: &str =
    "(def say (fn (xs) (match xs ((Nil) unit) ((Cons x r) (let ((u (println x))) (say r))))))";

#[test]
fn std_random_matches_natively() {
    let seeds = [
        "0",
        "1",
        "-1",
        "42",
        "-4611686018427387904",
        "4611686018427387903",
    ];
    let raws: Vec<String> = seeds
        .iter()
        .map(|s| format!("(Cons \"seed {s}\" (full 20 (random-from-seed {s})))"))
        .collect();
    let src = format!(
        "(namespace t)
(use std.random)
(use std.list)
(use std.queue)
(use std.heap)
{SAY}
(def ints (fn (lo hi n g) (if (<= n 0) (Nil) (match (random-int lo hi g) ((Pair v h) (Cons (show v) (ints lo hi (- n 1) h)))))))
(def full (fn (n g) (ints -4611686018427387904 4611686018427387903 n g)))
(def floats (fn (n g) (if (<= n 0) (Nil) (match (random-float g) ((Pair v h) (Cons (show v) (floats (- n 1) h)))))))
(def bools (fn (n g) (if (<= n 0) (Nil) (match (random-bool g) ((Pair v h) (Cons (show v) (bools (- n 1) h)))))))
(def main (fn () (let (
  (u1 (say (concat {raws})))
  (u2 (say (ints 0 9 20 (random-from-seed 0))))
  (u3 (say (ints -5 5 20 (random-from-seed 7))))
  (u4 (say (ints -4611686018427387904 0 20 (random-from-seed 5))))
  (u5 (say (ints 9 3 20 (random-from-seed 5))))
  (u6 (say (ints 0 4611686018427387902 5 (random-from-seed 0))))
  (u7 (say (floats 10 (random-from-seed 0))))
  (u8 (say (bools 10 (random-from-seed 0))))
  (u9 (match (random-split (random-from-seed 42)) ((Pair l r)
    (say (Cons (show l) (Cons (show r) (append (full 5 l) (full 5 r))))))))
  (u10 (say (Cons (show (random-shuffle (range 0 20) (random-from-seed 1))) (Nil))))
  (u11 (say (Cons (show (random-choose (Cons 10 (Cons 20 (Cons 30 (Nil)))) (random-from-seed 3)))
             (Cons (show (random-choose (the (List Int) (Nil)) (random-from-seed 3))) (Nil)))))
  (u12 (say (Cons (show (random-from-seed 42))
             (Cons (show (random-from-seed -4611686018427387904))
             (Cons (show (eq (random-from-seed 9) (random-from-seed 9)))
             (Cons (show (compare (random-from-seed 9) (random-from-seed 10))) (Nil)))))))
  (u13 (say (Cons (show (push-front 0 (push-back 9 (queue-from-list (range 1 5)))))
             (Cons (show (the (Queue Int) queue-empty))
             (Cons (show (eq (queue-from-list (range 0 4)) (push-back 3 (push-front 0 (queue-from-list (Cons 1 (Cons 2 (Nil))))))))
             (Cons (show (pop-back (queue-from-list (range 0 6)))) (Nil)))))))
  (u14 (say (Cons (show (heap-from-list (Cons 5 (Cons 1 (Cons 3 (Cons 1 (Nil)))))))
             (Cons (show (heap-insert 2 (the (Heap Int) heap-empty)))
             (Cons (show (heap-from-list-by (fn (a b) (compare b a)) (range 0 5)))
             (Cons (show (eq (heap-from-list (range 0 6)) (heap-merge (heap-from-list (Cons 5 (Cons 0 (Cons 2 (Nil))))) (heap-from-list (Cons 4 (Cons 1 (Cons 3 (Nil))))))))
             (Cons (show (heap-pop-min (heap-from-list (Cons 4 (Cons 2 (Cons 8 (Nil))))))) (Nil))))))))
  ) unit)))",
        raws = list(&raws)
    );
    let Some(out) = same_output("std_random_matches_natively", &src) else {
        return;
    };
    assert!(out.contains("\n-3770609173976601753\n"), "{out}");
    assert!(out.contains("(random-from-seed 42)"), "{out}");
    // Queue and Heap show their canonical forms natively too (L1).
    assert!(
        out.contains(
            "\n(queue-from-list (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 9 (Nil))))))))\n"
        ),
        "{out}"
    );
    assert!(
        out.contains("\n(heap-from-list (Cons 1 (Cons 1 (Cons 3 (Cons 5 (Nil))))))\n"),
        "{out}"
    );
}

/// Task 10's documents (json.al's `internal.corpus`, `number-cases`, `string-cases`,
/// `structure-cases` and `error-cases`), copied as alang string-literal bodies.
const DOCS: &[&str] = &[
    // internal.corpus
    r#" {\"a\": [1, 2.5, -0, 1e2, true, null, \"x\\u00e9\\ud83d\\ude00\\n\"], \"a\": {}} "#,
    r#"[]"#,
    r#"{}"#,
    r#"[[[]]]"#,
    r#"\"\""#,
    r#"  0  "#,
    r#"{\"\":\"\"}"#,
    r#"[1e-7,-1.5E3]"#,
    r#"{\"id\":7,\"name\":\"item 7 é\",\"tags\":[\"a\",\"b\\n\"],\"v\":7.5}"#,
    // internal.number-cases
    r#"0"#,
    r#"1"#,
    r#"-0"#,
    r#"10"#,
    r#"999999999999999"#,
    r#"-999999999999999"#,
    r#"1234567890123456"#,
    r#"9007199254740993"#,
    r#"4611686018427387903"#,
    r#"-4611686018427387904"#,
    r#"4611686018427387904"#,
    r#"-4611686018427387905"#,
    r#"4611686018427387910"#,
    r#"-4611686018427387910"#,
    r#"46116860184273879030"#,
    r#"-12"#,
    r#"123456789012345678901234567890"#,
    r#"1.0"#,
    r#"-0.0"#,
    r#"0.5"#,
    r#"1e2"#,
    r#"1e9"#,
    r#"1E+2"#,
    r#"1E-2"#,
    r#"-1.5e-3"#,
    r#"2.5e+0"#,
    r#"5e-324"#,
    r#"1e-400"#,
    r#"1e-999999999"#,
    r#"0e99999999999999999999"#,
    r#"1.7976931348623157e308"#,
    r#"[4611686018427387904,-4611686018427387905,46116860184273879030]"#,
    r#"[-1,20,3.25,-4e1]"#,
    // internal.string-cases
    r#"\"\""#,
    r#"\"x\\u00e9\\ud83d\\ude00\\n\""#,
    r#"\"\\\"\\\\\\/\\b\\f\\n\\r\\t\""#,
    r#"\"a\\\"b\\\\c\\/d\\\\\\\\\""#,
    r#"\"\\nab\\n\""#,
    r#"\"ab\\tcd\\rcd\\bcd\\fcd\\ncd\\/cd\\\"cd\\\\cd\\u0041cd\""#,
    r#"\"\\u0041\\u00E9\\u00e9\\u0100\\u2000\\uFFFF\\uabcd\\uABCD\""#,
    r#"\"\\ud800\\udc00\\udbff\\udfff\\ud7ff\\ue000\""#,
    r#"\"a\\u0000b\\u001F\""#,
    r#"\"\\\\u0041\""#,
    r#"[\"a\\tb\",\"\",\"\\\"\"]"#,
    // internal.structure-cases
    r#" \t\n\r[ 1 ,\t2\n]\r\n"#,
    r#"{\"a\":1,\"b\":2,\"a\":3}"#,
    r#"{ \"a\" : [ true , false , null ] ,\n\"\":{}}"#,
    r#"[[],{},[[]],[{}]]"#,
    r#"true"#,
    r#"false"#,
    r#" null "#,
    r#"[ ]"#,
    r#"{ }"#,
    // internal.error-cases
    r#""#,
    r#" "#,
    r#"["#,
    r#"[1,]"#,
    r#"[\"é\",]"#,
    r#"{\"a\":}"#,
    r#"01"#,
    r#"-01"#,
    r#"[] x"#,
    r#"1."#,
    r#"-"#,
    r#"[-]"#,
    r#"-a"#,
    r#"-/"#,
    r#"-:"#,
    r#"1.e2"#,
    r#"[1e]"#,
    r#"1e+"#,
    r#"1.5E-"#,
    r#"1e/"#,
    r#"1e:"#,
    r#"1e400"#,
    r#"[-1e400]"#,
    r#"1e999999999"#,
    r#"\"\\ud83d\""#,
    r#"\"\\ude00\""#,
    r#"\"\\udfff\""#,
    r#"\"\\udc00\""#,
    r#"\"\\udc00\\udc00\""#,
    r#"\"\\ud83dxudc00\""#,
    r#"\"\\ud83d\\Udc00\""#,
    r#"\"\\ud83dx\""#,
    r#"\"\\ud83d\\x\""#,
    r#"\"\\ud83d\\u0041\""#,
    r#"\"\\ud800\\udbff\""#,
    r#"\"\\ud800\\ue000\""#,
    r#"\"ab\\ud800\\u12\""#,
    r#"[1 2]"#,
    r#"[1"#,
    r#"{\"a\":1 \"b\":2}"#,
    r#"{\"a\":1"#,
    r#"{\"a\" 1}"#,
    r#"{\"a\""#,
    r#"{1:2}"#,
    r#"{\"a\":1,}"#,
    r#"{"#,
    r#"\"\t\""#,
    r#"\"abc"#,
    r#"{\"a"#,
    r#"\"\\x\""#,
    r#"\"😀\\x\""#,
    r#"\"\\"#,
    r#"\"\\u12g4\""#,
    r#"\"\\ug234\""#,
    r#"\"\\u1g34\""#,
    r#"\"\\u123g\""#,
    r#"\"\\u12"#,
    r#"tr"#,
    r#"[f"#,
    r#"nul"#,
    r#"fals"#,
    r#"[tru"#,
    r#"trué"#,
    r#"[tru]"#,
    r#"nx"#,
    r#"[tx"#,
    r#"NaN"#,
    r#"Infinity"#,
    r#"+1"#,
    r#".5"#,
    r#"'a'"#,
    r#"/"#,
    r#":"#,
];

/// The table entries json.al builds with `repeat` or from char codes, as alang expressions.
const BUILT_DOCS: &[&str] = &[
    r#"(string-append "\"" (string-append (repeat 91 "x") "\\n\""))"#,
    r#"(string-append "\"" (string-append (repeat 89 "x") "\\nyy\\n\""))"#,
    r#"(string-append "\"é😀 ]#!" (string-append (codes (Cons 127 (Cons 8232 (Nil)))) "\""))"#,
    r#"(string-append "1" (repeat 400 "0"))"#,
    r#"(string-append "\"a" (string-append (codes (Cons 0 (Nil))) "\""))"#,
    r#"(string-append "\"" (string-append (codes (Cons 31 (Nil))) "\""))"#,
    r#"(string-append (codes (Cons 65279 (Nil))) "[]")"#,
    r#"(string-append "[" (string-append (codes (Cons 0 (Nil))) "]"))"#,
    // 2,000 generated objects.
    r#"(string-append "[" (string-append (join "," (map (fn (i) (string-append "{\"id\":" (string-append (show i)
       (string-append ",\"v\":" (string-append (show (+. (int->float i) 0.25)) ",\"s\":\"é\\n\",\"t\":[true,null]}")))))
       (range 0 2000))) "]"))"#,
    // nesting at and past the depth bound.
    r#"(nested 512 "[" "" "]")"#,
    r#"(nested 513 "[" "" "]")"#,
    r#"(nested 512 "{\"a\":" "1" "}")"#,
    r#"(nested 513 "{\"a\":" "1" "}")"#,
    // arrays and objects alternating: 512 levels, then 1,200 (refused at the 513th opener).
    r#"(nested 256 "[{\"k\": " "0" "}]")"#,
    r#"(nested 600 "[{\"k\": " "[]" "}]")"#,
];

#[test]
fn std_json_matches_natively() {
    // Each document is paired with its index, which its report's first line names.
    let docs: Vec<String> = DOCS
        .iter()
        .map(|d| format!("\"{d}\""))
        .chain(BUILT_DOCS.iter().map(|d| d.to_string()))
        .enumerate()
        .map(|(i, d)| format!("(Pair {i} {d})"))
        .collect();
    let floats = [
        "0.1",
        "-0.0",
        "1.0e300",
        "5.0e-324",
        "1.7976931348623157e308",
        "#nan",
        "#inf",
        "#-inf",
    ];
    let src = format!(
        "(namespace t)
(use std.json)
(use std.list)
(use std.string)
{SAY}
(def codes (fn (cs) (from-chars (map int->char cs))))
(def nested (fn (d open mid close) (string-append (repeat d open) (string-append mid (repeat d close)))))
(def report (fn (p) (match p ((Pair i d) (let ((r (json-parse d)))
  (Cons (string-append \"doc \" (string-append (show i) (string-append \": \" (show r)))) (match r
    ((Ok j) (Cons (show (json-print j)) (Cons (show (json-pretty 2 j)) (Nil))))
    ((Err _) (Nil)))))))))
(def main (fn () (let (
  (u1 (say (concat-map report {docs})))
  (u2 (say (map (fn (x) (show (json-print (JFloat x)))) {floats})))
  (u3 (say (Cons (show (json-print (JObj (Cons (Pair \"a b\" (JArr (Cons (JInt 1) (Cons (JFloat #nan) (Nil))))) (Nil)))))
           (Cons (show (json-pretty 2 (JArr (Cons (JObj (Cons (Pair \"k\" (JFloat #-inf)) (Nil))) (Nil)))))
           (Cons (show (json-print (JObj (Cons (Pair \"q\\\"\\n\" (JFloat #inf)) (Nil))))) (Nil))))))
  ) unit)))",
        docs = list(&docs),
        floats = list(&floats.map(String::from)),
    );
    let Some(out) = same_output("std_json_matches_natively", &src) else {
        return;
    };
    // 513 arrays, 513 objects and the 600 alternating pairs are refused; the three 512-level
    // documents parse (natively too: the native stack holds them).
    assert_eq!(out.matches("nesting deeper than 512").count(), 3);
    assert!(
        out.contains("(Pair \"id\" (JInt 1999))"),
        "the generated array parses"
    );
    assert!(
        out.starts_with("doc 0: (Ok "),
        "reports name their document"
    );
}

/// A `main` that leaves only std's Fs unhandled builds: the binary runs it under `with-real-fs`
/// (V8 Task 11), and writes the file. Skipped, with a warning, when clang is missing.
#[test]
fn a_main_that_writes_lines_builds_and_runs() {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping a_main_that_writes_lines_builds_and_runs");
        return;
    }
    let dir = tempfile::Builder::new()
        .prefix("alang-std-native-")
        .tempdir()
        .unwrap();
    let f = dir.path().join("out.txt");
    let f = f.to_str().unwrap();
    assert!(!f.contains(['\\', '"']), "temp dir needs escaping: {f}");
    let c = image(&format!(
        "(use std.fs) (use std.list)\n\
         (def main (fn (u) (let ((r (write-lines (Cons \"x\" (Nil)) \"{f}\"))) unit)))"
    ));
    let out = dir.path().join("prog");
    alang_llvm::build(&c, "main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    let o = Command::new(&out)
        .env("ALANG_CHECK_LEAKS", "1")
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&o.stderr), "");
    assert_eq!(o.status.code(), Some(0));
    assert_eq!(std::fs::read_to_string(f).unwrap(), "x\n");
}

/// A `main` that leaves std's Fs and another effect unhandled is still refused.
#[test]
fn a_main_leaving_fs_and_ask_unhandled_is_refused() {
    let c = image(
        "(use std.fs)\n(effect Ask (ask : (-> Int)))\n\
         (def main (fn (u) (let ((n (ask)) (r (read-lines \"x\"))) unit)))",
    );
    let dir = tempfile::Builder::new()
        .prefix("alang-std-native-")
        .tempdir()
        .unwrap();
    let ds = alang_llvm::build(&c, "main", &dir.path().join("prog")).unwrap_err();
    assert_eq!(ds[0].code, "type.unhandled_effect", "{ds:#?}");
    assert!(
        ds[0].message.contains("Ask") && ds[0].message.contains("Fs"),
        "{ds:#?}"
    );
    let hint = ds[0].hint.as_deref().unwrap();
    assert!(
        hint.starts_with("wrap main's body in (handle …)")
            && hint.contains("Fs alone is handled here by with-real-fs"),
        "{hint}"
    );
}
