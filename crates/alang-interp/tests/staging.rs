#![allow(clippy::result_large_err)]

use alang_interp::*;
use alang_store::Codebase;

fn cb(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(defs).unwrap_or_else(|d| panic!("{d:#?}"));
    c
}

fn run(c: &Codebase, e: &str) -> Result<String, Vec<alang_syntax::Diagnostic>> {
    eval(
        c,
        e,
        &Config {
            check_leaks: true,
            ..Config::default()
        },
    )
    .map(|r| match r.outcome {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    })
}

const POWER: &str = "(def power (fn (n x) (if (<= n 0) (quote 1) (quote (* (splice x) (splice (power (- n 1) x)))))))\n\
                     (def cube : (-> Int Int) (splice (quote (fn (y) (splice (power 3 (quote y)))))))";

#[test]
fn splices_expand_on_use() {
    let c = cb(POWER);
    assert_eq!(run(&c, "(cube 3)").unwrap(), "27");
    assert_eq!(run(&c, "(+ (cube 2) (cube 1))").unwrap(), "9");
    let c =
        cb("(def two (quote (+ 1 1)))\n(def four (splice (quote (+ (splice two) (splice two)))))");
    assert_eq!(run(&c, "four").unwrap(), "4");
}

#[test]
fn recursive_generated_code_refers_to_itself() {
    let c = cb(
        "(def count : (-> Int Int) (splice (quote (fn (n) (if (<= n 0) 0 (+ 1 (count (- n 1))))))))",
    );
    assert_eq!(run(&c, "(count 5)").unwrap(), "5");
}

#[test]
fn splice_errors() {
    // The generated `x = (+ 1 x)` is a CAF that refers to itself, exactly as if written by hand.
    let c = cb("(def x : Int (splice (quote (+ 1 x))))");
    assert_eq!(run(&c, "x").unwrap_err()[0].code, "eval.cyclic_init");
    // Running w's splice expression (stage 0) needs w's own expansion.
    let c = cb("(def s : (Code Int) (quote 1))\n(def w : Int (splice (let ((u w)) s)))");
    assert_eq!(run(&c, "w").unwrap_err()[0].code, "eval.splice_cycle");
    // A fault while running a splice is blamed on the spliced definition.
    let c = cb("(def boom : Int (splice (panic \"no\")))");
    let d = &run(&c, "boom").unwrap_err()[0];
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.panic", Some("boom"))
    );
}

#[test]
fn generated_code_may_only_fault_or_diverge_when_it_is_evaluated() {
    // The splice's own effects are [exn div]; generated code that does IO when the definition
    // is first used would go beyond them.
    let c = cb("(def loud : Unit (splice (quote (println \"x\"))))");
    let d = &run(&c, "loud").unwrap_err()[0];
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.splice_ill_typed", Some("loud"))
    );
    assert!(d.message.contains("[io exn]"), "{d:?}");
    // A generated function may have any effects in its row: calling it is not evaluating it.
    let c = cb("(def say : (-> String Unit) (splice (quote (fn (s) (println s)))))");
    assert_eq!(run(&c, "(say \"hi\")").unwrap(), "unit");
}

/// About 2.5 times what running one of the splices below takes (about 11,000 steps).
const MAX_STEPS: u64 = 27_500;

#[test]
fn old_versions_of_splice_definitions_recheck_against_their_own_type() {
    let mut c = cb("(def s : Int (splice (quote 1)))\n(def u (fn (x) (+ s x)))");
    c.update("s", "(def s : String (splice (quote \"a\")))")
        .unwrap_or_else(|d| panic!("{d:#?}"));
    // `u` still uses the old `s`, whose splice is re-checked against its own type, `Int`.
    assert_eq!(run(&c, "(u 1)").unwrap(), "2");
}

#[test]
fn lowering_errors_in_a_splice_are_blamed_on_its_definition() {
    let c = cb("(def a : Int (splice (let ((u (quote (quote 1)))) (quote 0))))");
    let d = &run(&c, "a").unwrap_err()[0];
    assert_eq!(
        (d.code.as_str(), d.path.as_deref()),
        ("eval.unsupported", Some("a"))
    );
}

#[test]
fn splices_share_one_budget() {
    // The spin counts differ so that the four definitions are four members, not one.
    let c = cb("(def spin (fn (n) (if (eq n 0) 0 (spin (- n 1)))))\n\
                (def k1 : Int (splice (let ((u (spin 1000))) (quote 1))))\n\
                (def k2 : Int (splice (let ((u (spin 1001))) (quote 1))))\n\
                (def k3 : Int (splice (let ((u (spin 1002))) (quote 1))))\n\
                (def k4 : Int (splice (let ((u (spin 1003))) (quote 1))))");
    let config = Config {
        max_steps: MAX_STEPS,
        ..Config::default()
    };
    // One splice alone fits easily.
    assert!(eval(&c, "k1", &config).is_ok());
    let ds = eval(&c, "(+ k1 (+ k2 (+ k3 k4)))", &config).unwrap_err();
    assert_eq!(ds[0].code, "eval.budget_exceeded", "{ds:#?}");
}

#[test]
fn splice_output_comes_before_the_program_output() {
    let c = cb("(def k : Int (splice (let ((u (println \"gen\"))) (quote 1))))");
    let r = eval(&c, "k", &Config::default()).unwrap();
    assert_eq!(r.stdout, "gen\n");
    assert_eq!(r.outcome, EvalOutcome::Value("1".into()));
    let r = eval(&c, "(let ((u (println \"main\"))) k)", &Config::default()).unwrap();
    assert_eq!(r.stdout, "gen\nmain\n");
}

#[test]
fn a_shared_expansion_cache_runs_each_splice_once() {
    let c = cb("(def k : Int (splice (let ((u (println \"gen\"))) (quote 1))))");
    let mut cache = Expansions::default();
    let r = eval_with(&c, "k", &Config::default(), &mut cache, None).unwrap();
    assert_eq!(r.stdout, "gen\n");
    let r = eval_with(&c, "(+ k 1)", &Config::default(), &mut cache, None).unwrap();
    assert!(!r.stdout.contains("gen"), "{r:?}");
    assert_eq!(r.outcome, EvalOutcome::Value("2".into()));
    // A cleared cache runs the splice again.
    cache.clear();
    let r = eval_with(&c, "k", &Config::default(), &mut cache, None).unwrap();
    assert_eq!(r.stdout, "gen\n");
}

#[test]
fn eval_with_an_io_sends_splice_output_then_the_program_output_there() {
    let c = cb("(def k : Int (splice (let ((u (println \"gen\"))) (quote 1))))");
    let mut io = CapturedIo::default();
    let r = eval_with(
        &c,
        "(let ((u (println \"main\"))) k)",
        &Config::default(),
        &mut Expansions::default(),
        Some(&mut io),
    )
    .unwrap();
    assert_eq!(r.stdout, "");
    assert_eq!(io.stdout, "gen\nmain\n");
    assert_eq!(r.outcome, EvalOutcome::Value("1".into()));
}

#[test]
fn quoted_namespaced_constructors_splice_back() {
    let c = cb("(data geo.Shape (geo.Circle Float) (geo.Square Float))\n\
                (def mk (quote (geo.Circle 2.0)))\n\
                (def c : geo.Shape (splice mk))");
    assert_eq!(run(&c, "c").unwrap(), "(Circle 2.0)");
}

#[test]
fn splicing_a_namespaced_constructor_into_an_old_type_uses_the_old_name() {
    let mut c = cb(
        "(data geo.Shape (geo.Circle Float))\n(def mk (quote (geo.Circle 1.0)))\n\
                    (def old : geo.Shape (splice mk))",
    );
    c.update("geo.Shape", "(data geo.Shape (geo.Circle Int))")
        .unwrap_or_else(|d| panic!("{d:#?}"));
    // `old` keeps the old type, so it is spliced against that version's constructor.
    assert_eq!(run(&c, "old").unwrap(), "(Circle 1.0)");
}

#[test]
fn an_expanded_splice_definition_points_every_origin_at_its_splice() {
    let c = cb("(def two (quote 2))\n(def four (splice (quote (+ (splice two) (splice two)))))");
    let cx = c.eval_context().unwrap();
    let checked =
        alang_types::check_expr(cx.env(), &alang_syntax::parse_expr("(+ four 1)").unwrap())
            .unwrap();
    let entry = cx.convert(&checked).unwrap();
    let config = Config::default();
    let mut budget = Budget::new(&config);
    let prog = prepare(
        &c,
        &cx,
        &entry,
        Phase::Eval,
        &config,
        &mut budget,
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap_or_else(|d| panic!("{d:#?}"));
    let key = cx.resolver().term("four").unwrap();
    let funs: Vec<_> = prog.funs.iter().filter(|f| f.origin == Some(key)).collect();
    assert_eq!(funs.len(), 1, "four is one CAF initializer");
    let f = funs[0];
    for b in &f.blocks {
        assert!(
            b.origins
                .iter()
                .all(|o| *o == 0 || *o == alang_lower::NO_NODE),
            "{:?}",
            b.origins
        );
    }
    let marks: Vec<_> = f.blocks.iter().flat_map(|b| &b.marks).collect();
    assert_eq!(marks.len(), 1, "{marks:?}");
    assert!(marks[0].body && marks[0].node == 0);
    // The expanded body is a real application, so it emitted code with origins.
    assert!(f.blocks.iter().flat_map(|b| &b.origins).any(|o| *o == 0));
}
