//! std.random and std.json give the same output natively and in the interpreter (N5a spec §5,
//! plan Task 11): each test's `main` prints one value per line, and the native binary (run with
//! `ALANG_CHECK_LEAKS=1`) must print exactly what the interpreter prints, with no stderr and
//! exit 0. Skipped, with a warning, when clang is missing (as alang-llvm's differential tests
//! are).

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use alang_check::generate::{EDGE_MAGNITUDES, SPECIAL_FLOATS};
use alang_interp::{Config, EvalOutcome, eval};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;
use alang_syntax::format_float;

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
    same_output_within(name, src, Duration::from_secs(120))
}

/// `same_output`, with `timeout` for the interpreter run.
fn same_output_within(name: &str, src: &str, timeout: Duration) -> Option<String> {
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
            timeout,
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

/// `text` as an alang string literal: `\` and `"` escaped, every other char as it is (alang
/// strings may hold raw newlines and controls).
fn alang_string(text: &str) -> String {
    format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

/// std.fmt natively (N5b Task 9): every integer combinator on the Int edges at widths 0, 5 and
/// 25; the float combinators at 0, 2, 7 and 17 digits on the edge floats (N5a A1's special
/// values and magnitudes) and on 200 floats drawn from std.random (seed 7) and scaled by 1e-10 to
/// 1e20; five templates, two of them refused.
#[test]
fn std_fmt_matches_natively() {
    let ints = [
        "0",
        "1",
        "-1",
        "255",
        "-255",
        "1000",
        "-1000",
        "4611686018427387903",
        "-4611686018427387904",
    ];
    let edges: Vec<String> = SPECIAL_FLOATS
        .iter()
        .chain(&EDGE_MAGNITUDES)
        .map(|&f| format_float(f))
        .collect();
    let scales: Vec<String> = (-10..=20)
        .map(|k| format_float(format!("1e{k}").parse().unwrap()))
        .collect();
    let templates = [
        (
            r#""{} + {} = {}""#,
            r#"(Cons "1" (Cons "2" (Cons "3" (Nil))))"#,
        ),
        (r#""{{literal}} {}""#, r#"(Cons "x" (Nil))"#),
        (r#""é{}ü{}""#, r#"(Cons "ß" (Cons "" (Nil)))"#),
        (r#""{} and {}""#, r#"(Cons "one" (Nil))"#),
        (r#""ab{c}""#, "(Nil)"),
    ]
    .map(|(t, args)| format!("(Pair {t} {args})"));
    let src = format!(
        "(namespace t)
(use std.list)
(use std.fmt)
(use std.random)
{SAY}
(def int-lines (fn (n) (append
  (Cons (show n) (Cons (fmt-hex n) (Cons (fmt-bin n) (Cons (fmt-thousands n) (Nil)))))
  (map (fn (w) (fmt-int-pad w n)) (Cons 0 (Cons 5 (Cons 25 (Nil))))))))
(def float-lines (fn (x) (Cons (show x) (concat-map (fn (d)
  (Cons (fmt-float-fixed d x) (Cons (fmt-float-sci d x) (Cons (fmt-percent d x) (Nil)))))
  (Cons 0 (Cons 2 (Cons 7 (Cons 17 (Nil)))))))))
(def scales {scales})
; n floats from g, scaled by the scales in turn, every other one negated.
(def randoms (fn (n ss g) (if (<= n 0) (Nil) (match ss
  ((Nil) (randoms n scales g))
  ((Cons s rest) (match (random-float g) ((Pair v h)
    (Cons (if (eq (% n 2) 0) (*. v s) (-. 0.0 (*. v s))) (randoms (- n 1) rest h)))))))))
(def main (fn () (let (
  (u1 (say (concat-map int-lines {ints})))
  (u2 (say (concat-map float-lines {edges})))
  (u3 (say (concat-map float-lines (randoms 200 scales (random-from-seed 7)))))
  (u4 (say (map (fn (p) (match p ((Pair tm args) (show (fmt-template tm args))))) {templates})))
  (u5 (say (Cons (fmt-pad-left 6 \"é\") (Cons (fmt-pad-right 6 \"ab\")
    (Cons (fmt-template! \"<{{}}>\" (Cons \"ok\" (Nil))) (Nil))))))
  ) unit)))",
        scales = list(&scales),
        ints = list(&ints.map(String::from)),
        edges = list(&edges),
        templates = list(&templates),
    );
    let Some(out) = same_output("std_fmt_matches_natively", &src) else {
        return;
    };
    for line in [
        "\n-4,611,686,018,427,387,904\n",
        "\n-000000000000000000000001\n",
        "\n(Err (FmtError 7 \"more holes than arguments\"))\n",
        "\n(Ok \"{literal} x\")\n",
        "\n1.00e300\n",
    ] {
        assert!(out.contains(line), "{line:?} in {out}");
    }
}

/// The patterns of `std_regex_matches_natively`: every construct of N5b B15 (classes and their
/// complements, (?i), \x escapes, named groups, lazy and counted repetitions, \b, anchors, a
/// literal {) and the corpus's pathological loops.
const PATTERNS: [&str; 40] = [
    r"a",
    r"abc",
    r"a|b|c",
    r"(a|b)+",
    r"a*",
    r"a+?",
    r"a??b",
    r"[a-z]+",
    r"[^a-z ]+",
    r"\d+",
    r"\D+",
    r"\w+",
    r"\W+",
    r"\s+",
    r"\S+",
    r"\b\w+\b",
    r"^\w+",
    r"\w+$",
    r"^$",
    r"(?i)quick|fox",
    r"(?i)[A-C]+",
    r"(?i)[^a]+",
    r"caf\x{e9}",
    r"\xe9|ü|\x{8a9e}",
    r"(?<word>[a-z]+)(?<num>\d+)",
    r"(?<k>\w)=(?<v>\d+)",
    r"a{2}",
    r"a{2,3}",
    r"a{2,}?",
    r"(?:ab|a){1,3}?",
    r".",
    r".+",
    r"(?:a|b)*c",
    r"x*",
    r"(a*)*b",
    r"(a|a)*b",
    r"(?:a+)+b",
    r"[\d\s]+",
    r"\.|\$|\(|\)|\n|\t",
    r"[\x{65e5}-\x{8a9e}]+|a{,2}",
];

/// Patterns regex-compile refuses, one reason each.
const BAD_PATTERNS: [&str; 10] = [
    r"(",
    r"a)",
    r"[a",
    r"a**",
    r"\q",
    r"(?<1x>a)",
    r"a{1001}",
    r"x{2,1}",
    r"\x{110000}",
    r"(?<n>a)(?<n>b)",
];

/// std.regex natively (N5b Task 9): for each of `PATTERNS` on ten subjects (ASCII, accented and
/// CJK text, the empty string, 2,000 a's), the span and groups of regex-find, the texts of
/// regex-find-all, a regex-replace using $1, ${word} and $$, and regex-split; then the
/// RegexErrors of `BAD_PATTERNS`. About 350M interpreter steps, most of them on the 2,000 a's,
/// hence the long timeout.
#[test]
fn std_regex_matches_natively() {
    let subjects = [
        r#""""#,
        r#""hello world""#,
        r#""abc123 def_45 !?""#,
        r#""The Quick brown FOX""#,
        r#""aaa bbb aaab""#,
        r#""naïve café über ü""#,
        r#""日本語テキスト 123""#,
        r#""x=1, y=22; z=333 (a.b$)""#,
        r#""line1\nline2\tend""#,
        r#"(repeat 2000 "a")"#,
    ]
    .map(String::from);
    let patterns: Vec<String> = PATTERNS.iter().map(|p| alang_string(p)).collect();
    let bad: Vec<String> = BAD_PATTERNS.iter().map(|p| alang_string(p)).collect();
    let src = format!(
        "(namespace t)
(use std.list)
(use std.string)
(use std.regex)
{SAY}
(def groups (fn (m) (Pair (map (fn (i) (match-group i m)) (range 0 4))
  (map (fn (n) (match-named n m)) (Cons \"word\" (Cons \"num\" (Cons \"k\" (Cons \"v\" (Nil)))))))))
(def runs (fn (re s) (Cons (match (regex-find re s)
    ((Some m) (show (Pair (Pair (match-start m) (match-end m)) (groups m))))
    ((None) \"no match\"))
  (Cons (show (map match-text (regex-find-all re s)))
  (Cons (show (regex-replace re \"<$1|${{word}}|$$>\" s))
  (Cons (show (regex-split re s)) (Nil)))))))
(def subjects {subjects})
(def report (fn (p) (let ((c (regex-compile p))) (Cons (show c) (match c
  ((Ok re) (concat-map (fn (s) (runs re s)) subjects))
  ((Err _) (Nil)))))))
(def main (fn () (let (
  (u1 (say (concat-map report {patterns})))
  (u2 (say (map (fn (p) (show (regex-compile p))) {bad})))
  ) unit)))",
        subjects = list(&subjects),
        patterns = list(&patterns),
        bad = list(&bad),
    );
    let Some(out) =
        same_output_within("std_regex_matches_natively", &src, Duration::from_secs(600))
    else {
        return;
    };
    assert_eq!(
        out.lines().filter(|l| l.starts_with("(Ok ")).count(),
        PATTERNS.len()
    );
    assert_eq!(
        out.lines()
            .filter(|l| l.starts_with("(Err (RegexError "))
            .count(),
        BAD_PATTERNS.len()
    );
    for line in [
        // (?<word>[a-z]+)(?<num>\d+) on "abc123 def_45 !?".
        "\n(Pair (Pair 0 6) (Pair (Cons (Some \"abc123\") (Cons (Some \"abc\") (Cons (Some \"123\") \
         (Cons (None) (Nil))))) (Cons (Some \"abc\") (Cons (Some \"123\") (Cons (None) (Cons (None) \
         (Nil)))))))\n",
        "\n(Err (RegexError 7 \"duplicate group name n\"))\n",
    ] {
        assert!(out.contains(line), "{line:?} in {out}");
    }
}

/// std.hashmap and std.hashtrie natively (N5b Task 9): 2,000 operations drawn from std.random
/// (seed 11; puts, removals, gets, updates and the odd clear) on a HashMap and a HashTrie side by
/// side, once with Int keys (half of them multiples of 4096, which share their low bytes) and
/// once with String keys. Every 100 operations: the sizes and the sum of what the gets found,
/// both sorted views, both unsorted views, the trie shown and its hash. hm-to-list's order
/// depends only on `hash`, which both backends compute alike, so it must agree too.
#[test]
fn std_hash_maps_match_natively() {
    let src = format!(
        "(namespace t)
(use std.list)
(use std.random)
(use std.hashmap)
(use std.hashtrie)
{SAY}
(data (Op k) (Put k Int) (Del k) (Get k) (Upd k) (Clr))
; Int keys 0..99, and 100..199 times 4096 (the same low bytes: FNV's weak case, N5b B12).
(def int-key (fn (k) (if (< k 100) k (* k 4096))))
(def op-of (fn (c k v) (cond
  ((< c 500) (Put k v))
  ((< c 700) (Del k))
  ((< c 850) (Get k))
  ((< c 999) (Upd k))
  (else (Clr)))))
(def gen-ops (fn (kf n g) (if (<= n 0) (Nil)
  (match (random-int 0 999 g) ((Pair c g1) (match (random-int 0 199 g1) ((Pair k g2) (match (random-int -1000 1000 g2) ((Pair v g3)
    (Cons (op-of c (kf k) v) (gen-ops kf (- n 1) g3)))))))))))
(def bump (fn (o) (match o ((Some v) (if (eq (% v 3) 0) (None) (Some (+ v 1)))) ((None) (Some 1)))))
(def trie-step (fn (op t) (match op
  ((Put k v) (ht-put k v t))
  ((Del k) (ht-remove k t))
  ((Get _) t)
  ((Upd k) (match (bump (ht-get k t)) ((Some v) (ht-put k v t)) ((None) (ht-remove k t))))
  ((Clr) ht-empty))))
; Applies op to m; the value a Get finds (0 when it finds none, and for every other op).
(def map-step (fn (op m) (match op
  ((Put k v) (let ((u (hm-put k v m))) 0))
  ((Del k) (let ((u (hm-remove k m))) 0))
  ((Get k) (match (hm-get k m) ((Some v) v) ((None) 0)))
  ((Upd k) (let ((u (hm-update bump k m))) 0))
  ((Clr) (let ((u (hm-clear m))) 0)))))
(def report (fn (i clears hits m t) (say
  (Cons (show (Pair i (Pair clears (Pair hits (Pair (hm-size m) (ht-size t))))))
  (Cons (show (hm-to-sorted-list m))
  (Cons (show (ht-to-sorted-list t))
  (Cons (show (hm-to-list m))
  (Cons (show (ht-to-list t))
  (Cons (show t)
  (Cons (show (hash t)) (Nil)))))))))))
(def is-clear (fn (op) (match op ((Clr) 1) (_ 0))))
(def run (fn (i ops m t clears hits) (match ops
  ((Nil) unit)
  ((Cons op rest) (let ((h (+ hits (map-step op m))) (t2 (trie-step op t)) (c (+ clears (is-clear op))))
    (let ((u (if (eq (% i 100) 99) (report i c h m t2) unit)))
      (run (+ i 1) rest m t2 c h)))))))
(def main (fn () (let (
  (u1 (run 0 (gen-ops int-key 2000 (random-from-seed 11)) (hm-new) ht-empty 0 0))
  (u2 (run 0 (gen-ops show 2000 (random-from-seed 11)) (hm-new) ht-empty 0 0))
  ) unit)))"
    );
    let Some(out) = same_output("std_hash_maps_match_natively", &src) else {
        return;
    };
    // Seven lines a report, 20 reports a run, two runs; the map and the trie hold the same
    // bindings at every report.
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 7 * 20 * 2);
    for r in lines.chunks(7) {
        assert_eq!(r[1], r[2], "{}", r[0]);
    }
    // Each run clears the map at least once: its last report, (Pair 1999 (Pair CLEARS …)).
    for r in lines.chunks(7 * 20) {
        let last = r[7 * 19];
        let clears: u32 = last
            .split_whitespace()
            .nth(3)
            .unwrap()
            .parse()
            .unwrap_or_else(|e| panic!("{last}: {e}"));
        assert!(last.starts_with("(Pair 1999 ") && clears >= 1, "{last}");
    }
}

/// Builds `src`'s `t.main` natively into a fresh temporary directory (kept alive by the
/// returned guard).
fn native_binary(name: &str, src: &str) -> (tempfile::TempDir, PathBuf) {
    let dir = tempfile::Builder::new()
        .prefix("alang-std-native-")
        .tempdir()
        .unwrap();
    let out = dir.path().join(name);
    alang_llvm::build(&image(src), "t.main", &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
    (dir, out)
}

/// Runs `bin` once; its wall time and stdout (it must exit 0 with no stderr).
fn timed_run(name: &str, bin: &Path) -> (Duration, String) {
    let started = Instant::now();
    let o = Command::new(bin).output().unwrap();
    let t = started.elapsed();
    assert_eq!(String::from_utf8_lossy(&o.stderr), "", "{name}");
    assert_eq!(o.status.code(), Some(0), "{name}");
    (t, String::from_utf8_lossy(&o.stdout).into_owned())
}

/// The HashMap beats std.map natively (N5b spec §4): 100,000 puts then 100,000 gets of
/// pseudo-random keys, timed as the best of three runs of each native binary. The runs
/// alternate (HashMap, std.map, three times), so a load spike slows both sides alike. Prints
/// both times; the plan's Execution notes record them.
#[test]
fn hashmap_beats_map_natively() {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping hashmap_beats_map_natively");
        return;
    }
    let body = |put: &str, get: &str, new: &str| {
        format!(
            "(namespace t) (use std.list) (use std.map) (use std.hashmap)
(def key (fn (i) (bit-and (* i 2862933555777941757) 1073741823)))
(def main (fn () (let ((m {new}))
  (let ((m2 (fold (fn (acc i) {put}) m (range 0 100000))))
    (println (show (fold (fn (s i) (match {get} ((Some v) (+ s v)) ((None) s))) 0 (range 0 100000))))))))"
        )
    };
    let hm = body(
        "(let ((u (hm-put (key i) i acc))) acc)",
        "(hm-get (key i) m2)",
        "(hm-new)",
    );
    let tree = body(
        "(map-put (key i) i acc)",
        "(map-get (key i) m2)",
        "map-empty",
    );
    let (_hm_dir, hm_bin) = native_binary("hashmap", &hm);
    let (_map_dir, map_bin) = native_binary("map", &tree);
    // The keys are distinct (multiplying by an odd number permutes the low 30 bits), so every
    // get finds its value: 0 + 1 + … + 99,999.
    let (mut t_hm, mut t_map) = (Duration::MAX, Duration::MAX);
    for _ in 0..3 {
        let (t, out) = timed_run("hashmap", &hm_bin);
        assert_eq!(out, "4999950000\n", "hashmap");
        t_hm = t_hm.min(t);
        let (t, out) = timed_run("map", &map_bin);
        assert_eq!(out, "4999950000\n", "map");
        t_map = t_map.min(t);
    }
    eprintln!("100k puts + gets natively: HashMap {t_hm:?}, std.map {t_map:?}");
    assert!(
        t_hm < t_map,
        "HashMap {t_hm:?} is not faster than std.map {t_map:?}"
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

/// P2: the real std.array functions over bit-packed `(Array Bool)`s (array-from-list,
/// array-to-list, array-map, array-fold, array-fill), at lengths around the byte boundary, and
/// the inline get/set on what they return, agree natively and in the interpreter.
#[test]
fn std_array_over_bool_arrays_matches_natively() {
    let src = "(namespace t)
(use std.list)
(use std.array)
(def pr (fn (x) (println (string-append (show x) (string-append \" \" (show (hash x)))))))
(def bools (fn (n) (map (fn (i) (eq 1 (% i 3))) (range 0 n))))
(def count (fn (a) (array-fold (fn (n b) (if b (+ n 1) n)) 0 a)))
(def each (fn (n) (match (array-from-list (bools n))
  ((None) (pr n))
  ((Some a) (let ((u (pr a)) (v (pr (array-to-list a))) (k (pr (count a)))
                  (m (pr (array-map (fn (b) (not b)) a))) (i (pr (array-map (fn (b) (if b 1 0)) a)))
                  (w (array-set! (- n 1) true a)) (x (pr (array-get (- n 1) a)))
                  (f (array-fill false a)) (y (pr a)) (z (pr (count a))))
              unit)))))
(def main (fn () (let ((u (map each (Cons 0 (Cons 1 (Cons 7 (Cons 8 (Cons 9 (Cons 17 (Cons 64 (Cons 65 (Nil)))))))))))
                       (b (array-new 10 true)) (v (pr (array-map (fn (x) (> x 0)) (array-new 3 1))))
                       (w (pr (array-to-list b))))
  unit)))";
    same_output("std_array_over_bool_arrays_matches_natively", src);
}

/// P4: std.array's index loops over Int, Bool, Char, String and nested arrays agree natively
/// and in the interpreter, on empty arrays too, including array-map's and array-fold's snapshot
/// of their input (f overwrites every element on each call, yet sees the elements as they were
/// at the call).
#[test]
fn std_array_matches_the_interpreter() {
    let src = "(namespace t)
(use std.array)
(use std.list)
(def pr (fn (x) (println (show x))))
(def each-array (fn (a f init g x) (let ((u (pr (array-to-list a)))
    (v (pr (array-fold f init a)))
    (w (match (array-map g a) ((Some b) (pr (array-to-list b))) ((None) (println \"no map\"))))
    (y (array-fill x a))
    (z (pr (array-to-list a))))
  unit)))
(def each (fn (n) (let ((is (range 0 n)))
  (let ((u (match (array-from-list (map (fn (i) (* i 3)) is))
          ((Some a) (each-array a (fn (s x) (+ s x)) 0 (fn (x) (+ x 1)) 7))
          ((None) (pr 0))))
        (v (match (array-from-list (map (fn (i) (eq (% i 3) 0)) is))
          ((Some a) (each-array a (fn (s b) (if b (+ s 1) s)) 0 (fn (b) (not b)) true))
          ((None) (pr 0))))
        (w (match (array-from-list (map (fn (i) (int->char (+ 97 (% i 26)))) is))
          ((Some a) (each-array a (fn (s c) (Cons c s)) (Nil) (fn (c) (char->int c)) (int->char 122)))
          ((None) (pr 0))))
        (x (match (array-from-list (map (fn (i) (show i)) is))
          ((Some a) (each-array a (fn (s t) (string-append s t)) \"\" (fn (t) (string-length t)) \"z\"))
          ((None) (pr 0))))
        (y (match (array-from-list (map (fn (i) (array-new (+ 1 (% i 5)) (eq (% i 2) 0))) is))
          ((Some a) (each-array a (fn (s b) (+ s (array-length b))) 0 (fn (b) (array-to-list b)) (array-new 2 true)))
          ((None) (pr 0)))))
    unit))))
(def empties (fn (u) (let ((a (each-array (array-new 0 1) (fn (s x) (+ s x)) 5 (fn (x) (+ x 1)) 7))
                           (b (each-array (array-new 0 true) (fn (s b) (if b (+ s 1) s)) 5 (fn (b) (not b)) true))
                           (c (each-array (array-new 0 (int->char 97)) (fn (s c) (Cons c s)) (Nil) (fn (c) (char->int c)) (int->char 122)))
                           (d (each-array (array-new 0 \"s\") (fn (s t) (string-append s t)) \"i\" (fn (t) (string-length t)) \"z\"))
                           (e (each-array (array-new 0 (array-new 1 true)) (fn (s b) (+ s (array-length b))) 5 (fn (b) (array-to-list b)) (array-new 2 true))))
  unit)))
(def three (fn (u) (array-from-list (Cons 1 (Cons 2 (Cons 3 (Nil)))))))
(def snapshot (fn (u) (match (three unit)
  ((Some a) (let ((m (array-map (fn (x) (let ((v (array-fill 99 a))) x)) a))
                  (p (match m ((Some b) (pr (array-to-list b))) ((None) (pr 0))))
                  (q (pr (array-to-list a))))
              (match (three unit)
                ((Some c) (let ((f (pr (array-fold (fn (s x) (let ((v (array-fill 99 c))) (Cons x s))) (Nil) c)))
                                (g (pr (array-to-list c))))
                            unit))
                ((None) (pr 0)))))
  ((None) (pr 0)))))
(def main (fn () (let ((u (map each (Cons 1 (Cons 8 (Cons 9 (Cons 64 (Cons 65 (Nil))))))))
                       (e (empties unit))
                       (v (snapshot unit))
                       (w (pr (array-from-list (the (List Int) (Nil))))))
  unit)))";
    let Some(out) = same_output("std_array_matches_the_interpreter", src) else {
        return;
    };
    assert!(out.contains("(Nil)\n5\nno map\n(Nil)\n"), "{out}");
    assert!(out.contains("(Nil)\n\"i\"\nno map\n(Nil)\n"), "{out}");
    assert!(
        out.ends_with(
            "(Cons 1 (Cons 2 (Cons 3 (Nil))))\n(Cons 99 (Cons 99 (Cons 99 (Nil))))\n\
             (Cons 3 (Cons 2 (Cons 1 (Nil))))\n(Cons 99 (Cons 99 (Cons 99 (Nil))))\n(None)\n"
        ),
        "{out}"
    );
}

/// P4's std.array benchmark source (spec §8): each `t.main-<w>` runs one std.array function 20
/// times over a 1,000,000-element array.
const STD_ARRAY_BENCH: &str = "(use std.array)
(use std.list)
(def t.fold-int (fn (a k acc) (if (>= k 20) acc (t.fold-int a (+ k 1) (+ acc (array-fold (fn (s x) (+ s x)) 0 a))))))
(def t.fold-bool (fn (a k acc) (if (>= k 20) acc (t.fold-bool a (+ k 1) (+ acc (array-fold (fn (s x) (if x (+ s 1) s)) 0 a))))))
(def t.map-int (fn (a k acc) (if (>= k 20) acc (t.map-int a (+ k 1) (match (array-map (fn (x) (+ x 1)) a) ((Some b) (+ acc (array-get (- (array-length b) 1) b))) ((None) acc))))))
(def t.map-bool (fn (a k acc) (if (>= k 20) acc (t.map-bool a (+ k 1) (match (array-map (fn (x) (if x false true)) a) ((Some b) (if (array-get 0 b) acc (+ acc 1))) ((None) acc))))))
(def t.fill-int (fn (a k) (if (>= k 20) (array-get 0 a) (let ((u (array-fill k a))) (t.fill-int a (+ k 1))))))
(def t.to-list (fn (a k acc) (if (>= k 20) acc (t.to-list a (+ k 1) (+ acc (fold (fn (s x) (+ s 1)) 0 (array-to-list a)))))))
(def t.main-fold-int (fn () (println (show (t.fold-int (array-new 1000000 3) 0 0)))))
(def t.main-fold-bool (fn () (println (show (t.fold-bool (array-new 1000000 true) 0 0)))))
(def t.main-map-int (fn () (println (show (t.map-int (array-new 1000000 3) 0 0)))))
(def t.main-map-bool (fn () (println (show (t.map-bool (array-new 1000000 true) 0 0)))))
(def t.main-fill-int (fn () (println (show (t.fill-int (array-new 1000000 3) 0)))))
(def t.main-to-list (fn () (println (show (t.to-list (array-new 1000000 3) 0 0)))))";

/// The max RSS of one run of `bin`, in bytes, from `/usr/bin/time` (`-l` on macOS, bytes; `-v`
/// elsewhere, kbytes), or `None` when `/usr/bin/time` can't be run. (A copy of alang-llvm's
/// differential.rs helper.)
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

/// P4's std.array benchmarks (spec §8): each `t.main-<w>` of `STD_ARRAY_BENCH` is built from
/// one image and run once untimed; the best of 3 wall-clock runs is then printed, with the max
/// RSS of one more run. It never fails on time. Run with
/// `cargo test --release -p alang-mcp --test std_native -- --ignored --nocapture std_array_bench_timing`.
#[test]
#[ignore]
fn std_array_bench_timing() {
    if alang_llvm::find_clang().is_none() {
        eprintln!("warning: clang not found; skipping std_array_bench_timing");
        return;
    }
    let c = image(STD_ARRAY_BENCH);
    let dir = tempfile::Builder::new()
        .prefix("alang-std-array-bench-")
        .tempdir()
        .unwrap();
    for (w, want) in [
        ("fold-int", "60000000"),
        ("fold-bool", "20000000"),
        ("map-int", "80"),
        ("map-bool", "20"),
        ("fill-int", "19"),
        ("to-list", "20000000"),
    ] {
        let out = dir.path().join(w);
        alang_llvm::build(&c, &format!("t.main-{w}"), &out).unwrap_or_else(|ds| panic!("{ds:#?}"));
        let (_, got) = timed_run(w, &out);
        assert_eq!(got, format!("{want}\n"), "{w}");
        let best = (0..3)
            .map(|_| {
                let (t, got) = timed_run(w, &out);
                assert_eq!(got, format!("{want}\n"), "{w}");
                t
            })
            .min()
            .unwrap();
        println!(
            "{:>10.1} ms  {:>8} MB max RSS  std.array {w} (best of 3)",
            best.as_secs_f64() * 1000.0,
            max_rss_bytes(&out).map_or("n/a".to_string(), |b| format!("{:.1}", b as f64 / 1e6))
        );
    }
}
