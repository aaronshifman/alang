#![allow(clippy::result_large_err)]

use std::time::Duration;

use alang_interp::*;
use alang_store::Codebase;

fn cb(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap();
    }
    c
}

#[test]
fn values_types_and_output() {
    let c = cb("(def inc (fn (x) (+ x 1)))");
    let e = eval(&c, "(inc 41)", &Config::default()).unwrap();
    assert_eq!(
        (e.outcome, e.type_text.as_str(), e.stdout.as_str()),
        (EvalOutcome::Value("42".into()), "Int", "")
    );
    let e = eval(&c, "(let ((u (println \"hi\"))) inc)", &Config::default()).unwrap();
    assert_eq!(
        (e.outcome, e.type_text.as_str(), e.stdout.as_str()),
        (
            EvalOutcome::Value("<function>".into()),
            "(-> Int Int)",
            "hi\n"
        )
    );
    let e = eval(&c, "(exit 3)", &Config::default()).unwrap();
    assert_eq!(e.outcome, EvalOutcome::Exited(3));
}

#[test]
fn errors_are_diagnostics() {
    let c = cb("(def boom (fn (x) (let ((u (println \"before\"))) (/ x 0))))");
    let d = &eval(&c, "(boom 1)", &Config::default()).unwrap_err()[0];
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.div_by_zero", Some("boom/body/fn-body/let-body"))
    );
    assert!(d.message.contains("`boom`"), "{}", d.message);
    assert!(d.hint.as_deref().unwrap_or("").contains("before"), "{d:?}");
    assert_eq!(
        eval(&c, "(quote 1)", &Config::default()).unwrap().outcome,
        EvalOutcome::Value("(quote 1)".into())
    );
    assert_eq!(
        eval(&c, "(boom", &Config::default()).unwrap_err()[0].code,
        "parse.unexpected_eof"
    );
    assert_eq!(
        eval(&c, "(boom \"x\")", &Config::default()).unwrap_err()[0].code,
        "type.mismatch"
    );
    let tiny = Config {
        max_steps: 100,
        timeout: Duration::from_secs(5),
        ..Config::default()
    };
    let spin = cb("(def spin (fn (n) (spin n)))");
    assert_eq!(
        eval(&spin, "(spin 0)", &tiny).unwrap_err()[0].code,
        "eval.budget_exceeded"
    );
}

#[test]
fn faults_blame_the_exact_definition() {
    let c = cb("(def a/b (fn (x) (/ x 0)))");
    let d = &eval(&c, "(a/b 1)", &Config::default()).unwrap_err()[0];
    assert_eq!(d.path.as_deref(), Some("a/b/body/fn-body"));
    assert!(d.message.contains("`a/b`"), "{}", d.message);
    let d = &eval(&cb(""), "((fn (g) (g 1 0)) %)", &Config::default()).unwrap_err()[0];
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.div_by_zero", Some("expr"))
    );
}

#[test]
fn the_output_hint_keeps_the_tail() {
    let long = format!("{}é{}END", "a".repeat(3000), "b".repeat(1996));
    let src = format!("(let ((u (print \"{long}\"))) (/ 1 0))");
    let d = &eval(&cb(""), &src, &Config::default()).unwrap_err()[0];
    let hint = d.hint.as_deref().unwrap();
    assert!(hint.ends_with("END"), "{hint}");
    assert!(hint.contains('…'), "{hint}");
    assert!(!hint.contains("aa"), "{hint}");
    assert!(hint.len() < 2100, "{}", hint.len());
}

#[test]
fn leak_checks_pass_and_cycles_are_reported() {
    let c = cb("");
    let strict = Config {
        check_leaks: true,
        ..Config::default()
    };
    eval(&c, "(string-append \"a\" \"b\")", &strict).unwrap();
    // A Ref holding a closure that captures the Ref. (A Ref holding an Array holding the Ref
    // would need an infinite type.)
    let cyc =
        "(let ((r (ref (fn (x) (+ x 1)))) (f (fn (x) ((ref-get r) x))) (u (ref-set! r f))) 1)";
    assert_eq!(eval(&c, cyc, &strict).unwrap_err()[0].code, "internal");
    assert!(eval(&c, cyc, &Config::default()).is_ok());
    // An Array holding a constructor that holds the Array.
    let c = cb("(data Node (Leaf) (Node (Array Node)))");
    let cyc = "(let ((a (array-new 1 (Leaf))) (u (array-set! a 0 (Node a)))) 1)";
    assert_eq!(eval(&c, cyc, &strict).unwrap_err()[0].code, "internal");
    assert!(eval(&c, cyc, &Config::default()).is_ok());
}

#[test]
fn allocating_past_the_heap_limit_faults() {
    let c = cb("(data (List a) (Nil) (Cons a (List a)))
(def build (fn (n acc) (if (eq n 0) acc (build (- n 1) (Cons n acc)))))");
    let small = Config {
        max_heap_words: 10_000,
        ..Config::default()
    };
    // A list of 1000 cells fits; one of 100000 does not.
    let e = eval(&c, "(let ((l (build 1000 (Nil)))) 0)", &small).unwrap();
    assert_eq!(e.outcome, EvalOutcome::Value("0".into()));
    let d = &eval(&c, "(let ((l (build 100000 (Nil)))) 0)", &small).unwrap_err()[0];
    assert_eq!(d.code, "eval.out_of_memory", "{d:?}");
    // Strings count by their bytes, and a big array is refused before it is made.
    let d = &eval(&c, "(array-new 1000000 0)", &small).unwrap_err()[0];
    assert_eq!(d.code, "eval.out_of_memory", "{d:?}");
    let c2 = cb("(def dbl (fn (s n) (if (eq n 0) s (dbl (string-append s s) (- n 1)))))");
    let d = &eval(&c2, "(string-length (dbl \"x\" 20))", &small).unwrap_err()[0];
    assert_eq!(d.code, "eval.out_of_memory", "{d:?}");
    // The default limit stops the review's example long before it exhausts the machine.
    let e = eval(&c2, "(string-length (dbl \"x\" 10))", &Config::default()).unwrap();
    assert_eq!(e.outcome, EvalOutcome::Value("1024".into()));
}

#[test]
fn large_output_is_truncated_with_a_marker() {
    let c = cb("(def rep (fn (s n) (if (eq n 0) unit (let ((u (print s))) (rep s (- n 1))))))");
    let config = Config {
        max_stdout: 1000,
        ..Config::default()
    };
    let e = eval(&c, "(rep \"0123456789\" 250)", &config).unwrap();
    let (kept, marker) = e.stdout.split_at(1000);
    assert_eq!(kept, "0123456789".repeat(100));
    assert_eq!(marker, "\n…[output truncated: 1500 more bytes]");
    assert_eq!(Config::default().max_stdout, 1 << 20);
    assert_eq!(Config::default().max_heap_words, 50_000_000);
}

#[test]
fn stderr_and_stdin_are_captured() {
    let c = cb("");
    let e = eval(
        &c,
        "(let ((u (eprintln \"oops\")) (v (print \"out\"))) (read-line))",
        &Config::default(),
    )
    .unwrap();
    assert_eq!(e.stdout, "out");
    assert_eq!(e.stderr, "oops\n");
    // eval has no stdin.
    assert_eq!(e.outcome, EvalOutcome::Value("(None)".into()));

    let mut io = CapturedIo::default();
    io.stdin.push_back("first".into());
    let e = eval_with(
        &c,
        "(read-line)",
        &Config::default(),
        &mut Default::default(),
        Some(&mut io),
    )
    .unwrap();
    assert_eq!(e.outcome, EvalOutcome::Value("(Some \"first\")".into()));
}

#[test]
fn constructors_show_without_their_namespace() {
    let c = cb("(data geo.Shape (geo.Circle Float))");
    let e = eval(&c, "(geo.Circle 1.5)", &Config::default()).unwrap();
    assert_eq!(e.outcome, EvalOutcome::Value("(Circle 1.5)".into()));
    assert_eq!(e.type_text, "geo.Shape");
}

#[test]
fn eval_resolves_namespaced_names() {
    let c = cb(
        "(namespace geo)\n(data Shape (Circle Float))\n(def r (fn (s) (match s ((Circle x) x))))\n(def one 1)",
    );
    let v = |src: &str| match eval(&c, src, &Config::default()).unwrap().outcome {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    };
    assert_eq!(v("one"), "1");
    assert_eq!(v("(geo.r (Circle 2.5))"), "2.5");
    assert_eq!(v("(use geo) (r (Circle 2.5))"), "2.5");
    assert_eq!(v("(namespace geo) (r (Circle 2.5))"), "2.5");
}

#[test]
fn resolver_errors_point_at_the_expression() {
    let c = cb("(namespace a)\n(def x 1)");
    let e = eval(&c, "(use nope) 1", &Config::default()).unwrap_err();
    assert_eq!(
        (e[0].code.as_str(), e[0].path.as_deref()),
        ("resolve.unknown_namespace", Some("expr"))
    );
}

#[test]
fn a_prepared_eval_runs_on_another_thread_against_its_snapshot() {
    let mut c = cb("(def x 1)");
    let p = prepare_eval(
        &c,
        "(+ x 1)",
        &Config::default(),
        &mut Expansions::default(),
    )
    .unwrap();
    assert_eq!(p.type_text, "Int");
    // The image changes after preparing; the prepared program does not.
    c.update("x", "(def x 41)").unwrap();
    let e = std::thread::spawn(move || p.run(None))
        .join()
        .unwrap()
        .unwrap_or_else(|f| panic!("{:#?}", f.locate(&c)));
    assert_eq!(e.outcome, EvalOutcome::Value("2".into()));
}

#[test]
fn time_waiting_to_run_is_not_running_time() {
    let c = cb("(def count (fn (n) (if (< n 1) 0 (count (- n 1)))))");
    // The wait is well over the timeout, and the run (still well over 4096 steps, so the
    // deadline is polled) takes well under it, even in a debug build.
    let config = Config {
        timeout: Duration::from_secs(2),
        ..Config::default()
    };
    let p = prepare_eval(&c, "(count 20000)", &config, &mut Expansions::default()).unwrap();
    std::thread::sleep(Duration::from_secs(3));
    let e = p
        .run(None)
        .unwrap_or_else(|f| panic!("{:#?}", f.locate(&c)));
    assert_eq!(e.outcome, EvalOutcome::Value("0".into()));
}

#[test]
fn a_fault_from_a_run_elsewhere_is_located_as_eval_locates_it() {
    let c = cb(
        "(def boom (fn (x) (let ((u (println \"before\"))) (/ x 0))))\n\
                (def outer (fn (x) (+ 1 (boom x))))",
    );
    let config = Config::default();
    let want = eval(&c, "(outer 1)", &config).unwrap_err();
    let p = prepare_eval(&c, "(outer 1)", &config, &mut Expansions::default()).unwrap();
    let failed = std::thread::spawn(move || p.run(None).err())
        .join()
        .unwrap()
        .expect("the run faults");
    let got = failed.locate(&c);
    assert_eq!(got, want);
    assert_eq!(want[0].code, "eval.div_by_zero");
    assert!(want[0].path.is_some(), "{want:#?}");
    let hint = want[0].hint.as_deref().unwrap();
    assert!(hint.contains("boom") && hint.contains("before"), "{hint}");
}
