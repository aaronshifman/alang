//! The solver process: labels, answers, isolation between queries, errors, timeouts, restarts.

use alang_smt::{Answer, Query, Sexp, Solver};
use std::time::Duration;

fn solver() -> Option<Solver> {
    let spec = alang_smt::test_solver()?;
    Some(Solver::start(&spec).expect("the solver starts"))
}

fn q(script: &str, values: &[&str]) -> Query {
    Query {
        script: script.into(),
        values: values.iter().map(|v| v.to_string()).collect(),
    }
}

#[test]
fn labels_with_name_and_version() {
    let Some(s) = solver() else { return };
    let l = s.label();
    assert!(l.starts_with("z3 ") || l.starts_with("cvc5 "), "{l}");
    assert!(
        l.split(' ')
            .nth(1)
            .is_some_and(|v| v.chars().next().unwrap().is_ascii_digit())
    );
}

#[test]
fn answers_sat_with_values_and_unsat() {
    let Some(mut s) = solver() else { return };
    let r = s.query(
        &q(
            "(declare-const x (_ BitVec 63)) (assert (= x (_ bv5 63)))",
            &["x"],
        ),
        Duration::from_secs(5),
    );
    assert_eq!(r.answer, Answer::Sat);
    assert_eq!(r.values.unwrap(), vec![Sexp::Atom(format!("#b{:063b}", 5))]);
    let r = s.query(&q("(assert false)", &[]), Duration::from_secs(5));
    assert_eq!(r.answer, Answer::Unsat);
}

#[test]
fn reads_multi_line_values_of_several_terms() {
    let Some(mut s) = solver() else { return };
    let r = s.query(
        &q(
            "(declare-datatypes ((|L| 0)) (((|nil|) (|cons| (|hd| Bool) (|tl| |L|)))))
             (declare-const |a b| |L|) (declare-const y Bool)
             (assert (= |a b| (|cons| true (|cons| false |nil|)))) (assert (not y))",
            &["|a b|", "y"],
        ),
        Duration::from_secs(5),
    );
    assert_eq!(r.answer, Answer::Sat);
    let v: Vec<String> = r.values.unwrap().iter().map(Sexp::to_string).collect();
    assert_eq!(v, ["(cons true (cons false nil))", "false"]);
}

#[test]
fn queries_do_not_leak_into_each_other() {
    let Some(mut s) = solver() else { return };
    let r = s.query(
        &q("(declare-const x Int) (assert (= x 1))", &[]),
        Duration::from_secs(5),
    );
    assert_eq!(r.answer, Answer::Sat);
    // x is gone after the pop, so declaring it again is fine and the old assertion is gone.
    let r = s.query(
        &q("(declare-const x Int) (assert (= x 2))", &[]),
        Duration::from_secs(5),
    );
    assert_eq!(r.answer, Answer::Sat);
}

#[test]
fn an_error_is_unknown_and_the_next_query_works() {
    let Some(mut s) = solver() else { return };
    let r = s.query(&q("(assert (= nope 1))", &[]), Duration::from_secs(5));
    assert!(
        matches!(&r.answer, Answer::Unknown(m) if m.starts_with("internal:")),
        "{r:?}"
    );
    assert_eq!(
        s.query(&q("(assert true)", &[]), Duration::from_secs(5))
            .answer,
        Answer::Sat
    );
}

#[test]
fn a_hard_query_times_out_and_the_solver_restarts() {
    let Some(mut s) = solver() else { return };
    // Factoring a 62-bit semiprime (2147483647 * 2147483629) by bit-blasting takes z3 seconds.
    let hard = "(declare-const a (_ BitVec 63)) (declare-const b (_ BitVec 63))
                (assert (= (bvmul a b) (_ bv4611685975477714963 63)))
                (assert (bvult (_ bv1 63) a)) (assert (bvult (_ bv1 63) b))
                (assert (bvult a (_ bv4294967296 63))) (assert (bvult b (_ bv4294967296 63)))";
    assert_eq!(
        s.query(&q(hard, &[]), Duration::from_millis(50)).answer,
        Answer::Timeout
    );
    assert_eq!(
        s.query(&q("(assert true)", &[]), Duration::from_secs(5))
            .answer,
        Answer::Sat
    );
}

#[test]
fn resolve_rejects_missing_and_accepts_none() {
    assert_eq!(alang_smt::SolverSpec::resolve(Some("none")), Ok(None));
    assert!(alang_smt::SolverSpec::resolve(Some("/nonexistent/z3")).is_err());
    assert!(alang_smt::SolverSpec::resolve(Some("relative/z3")).is_err());
}

#[test]
fn a_dead_solver_is_unknown_and_restarts() {
    let Some(mut s) = solver() else { return };
    let r = s.query(&q("(exit)", &[]), Duration::from_secs(5));
    assert_eq!(
        r.answer,
        Answer::Unknown("internal: the solver died".into()),
        "{r:?}"
    );
    assert_eq!(
        s.query(&q("(assert true)", &[]), Duration::from_secs(5))
            .answer,
        Answer::Sat
    );
}

#[test]
fn the_watchdog_kills_a_solver_that_overruns() {
    let Some(mut s) = solver() else { return };
    // The script's own check-sat runs before the query's timeout is set, so only the watchdog
    // (the timeout plus 500 ms) stops it.
    let hard = "(declare-const a (_ BitVec 63)) (declare-const b (_ BitVec 63))
                (assert (= (bvmul a b) (_ bv4611685975477714963 63)))
                (assert (bvult (_ bv1 63) a)) (assert (bvult (_ bv1 63) b))
                (assert (bvult a (_ bv4294967296 63))) (assert (bvult b (_ bv4294967296 63)))
                (check-sat)";
    let started = std::time::Instant::now();
    assert_eq!(
        s.query(&q(hard, &[]), Duration::from_millis(100)).answer,
        Answer::Timeout
    );
    assert!(
        started.elapsed() < Duration::from_secs(3),
        "{:?}",
        started.elapsed()
    );
    assert_eq!(
        s.query(&q("(assert true)", &[]), Duration::from_secs(5))
            .answer,
        Answer::Sat
    );
}

#[test]
fn an_unknown_for_another_reason_reports_it() {
    let Some(mut s) = solver() else { return };
    // Without model-based instantiation z3 cannot conclude `sat` for a quantified formula.
    // The option outlives the query, so this test has a solver to itself.
    let r = s.query(
        &q(
            "(set-option :smt.mbqi false) (declare-fun f (Int) Int)
             (assert (forall ((x Int)) (> (f x) 0)))",
            &[],
        ),
        Duration::from_secs(5),
    );
    assert!(
        matches!(&r.answer, Answer::Unknown(m) if m.contains("quantifiers")),
        "{r:?}"
    );
}

#[test]
fn a_restarted_solver_reports_values() {
    let Some(mut s) = solver() else { return };
    let hard = "(declare-const a (_ BitVec 63)) (declare-const b (_ BitVec 63))
                (assert (= (bvmul a b) (_ bv4611685975477714963 63)))
                (assert (bvult (_ bv1 63) a)) (assert (bvult (_ bv1 63) b))
                (assert (bvult a (_ bv4294967296 63))) (assert (bvult b (_ bv4294967296 63)))
                (check-sat)";
    assert_eq!(
        s.query(&q(hard, &[]), Duration::from_millis(50)).answer,
        Answer::Timeout
    );
    let r = s.query(
        &q("(declare-const y Bool) (assert y)", &["y"]),
        Duration::from_secs(5),
    );
    assert_eq!(r.answer, Answer::Sat);
    assert_eq!(r.values.unwrap(), [Sexp::Atom("true".into())]);
}

#[test]
fn a_deep_model_reads_without_overflow() {
    let Some(mut s) = solver() else { return };
    let r = s.query(
        &q(
            "(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
             (define-fun-rec build ((n Int)) L (ite (<= n 0) nil (cons n (build (- n 1)))))
             (declare-const l L) (assert (= l (build 1500)))",
            &["l"],
        ),
        Duration::from_secs(60),
    );
    assert_eq!(r.answer, Answer::Sat);
    // z3 prints the list through nested `let`s; count its conses without
    // recursing.
    let values = r.values.unwrap();
    let mut conses = 0;
    let mut todo: Vec<&Sexp> = values.iter().collect();
    while let Some(e) = todo.pop() {
        match e {
            Sexp::Atom(a) if a == "cons" => conses += 1,
            Sexp::List(items) => todo.extend(items),
            _ => {}
        }
    }
    assert_eq!(conses, 1500);
}

/// A fake z3: a shell script that answers the handshake, and answers `check-sat` and
/// `get-value` as a `; MODE-…` comment in the query asks.
fn fake_solver(test: &str) -> alang_smt::SolverSpec {
    // One file per process and test, so concurrent runs never rewrite a script in use.
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("fake-z3-{}-{test}.sh", std::process::id()));
    let script = r#"#!/bin/sh
if [ "$1" = "--version" ]; then echo "Z3 version 0.0 - fake"; exit 0; fi
mode=""
while IFS= read -r line; do
  case "$line" in
    *MODE-*) mode="${line#*MODE-}";;
    *'(get-info :name)'*) echo '(:name "Z3")';;
    *'(get-info :version)'*) echo '(:version "0.0")';;
    *'(check-sat)'*)
      case "$mode" in
        unsupported) echo unsupported; echo '; this is not supported';;
        maybe) echo maybe;;
        die-late) sleep 0.4; exit 1;;
        die) exit 1;;
        *) echo sat;;
      esac;;
    *'(get-value'*)
      case "$mode" in
        shape) echo '(x)';;
        *) echo '((x 1))';;
      esac;;
    *'(echo "@sync")'*) echo '@sync';;
  esac
done
"#;
    std::fs::write(&path, script).unwrap();
    use std::os::unix::fs::PermissionsExt;
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o755)).unwrap();
    let spec = alang_smt::SolverSpec::resolve(Some(path.to_str().unwrap()))
        .unwrap()
        .unwrap();
    assert_eq!(spec.flavour, alang_smt::Flavour::Z3);
    spec
}

#[test]
fn unsupported_and_misshapen_replies_are_internal_unknowns() {
    let mut s = Solver::start(&fake_solver("misshapen")).expect("the fake solver starts");
    assert_eq!(s.label(), "z3 0.0");
    let ask = |s: &mut Solver, mode: &str| {
        s.query(
            &q(&format!("; MODE-{mode}\n(assert true)"), &["x"]),
            Duration::from_secs(5),
        )
    };
    let r = ask(&mut s, "ok");
    assert_eq!(r.answer, Answer::Sat);
    assert_eq!(r.values.unwrap(), [Sexp::Atom("1".into())]);
    for (mode, want) in [
        ("unsupported", "internal: unsupported"),
        ("maybe", "internal: unexpected check-sat response `maybe`"),
        ("shape", "internal: unexpected get-value response `(x)`"),
    ] {
        assert_eq!(
            ask(&mut s, mode).answer,
            Answer::Unknown(want.into()),
            "{mode}"
        );
        // Each failure replaces the process; the next query gets a fresh one.
        assert_eq!(ask(&mut s, "ok").answer, Answer::Sat, "after {mode}");
    }
}

#[test]
fn a_stop_cancels_a_query_promptly_and_the_solver_recovers() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    let Some(mut s) = solver() else { return };
    let stopped = Arc::new(AtomicBool::new(false));
    let flag = stopped.clone();
    s.set_stop(Some(Arc::new(move || flag.load(Ordering::SeqCst))));
    // The factoring query of `a_hard_query_times_out_and_the_solver_restarts`: over a minute.
    let hard = "(declare-const a (_ BitVec 63)) (declare-const b (_ BitVec 63))
                (assert (= (bvmul a b) (_ bv4611685975477714963 63)))
                (assert (bvult (_ bv1 63) a)) (assert (bvult (_ bv1 63) b))
                (assert (bvult a (_ bv4294967296 63))) (assert (bvult b (_ bv4294967296 63)))";
    let later = stopped.clone();
    let stopper = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(200));
        later.store(true, Ordering::SeqCst);
    });
    let start = std::time::Instant::now();
    let r = s.query(&q(hard, &[]), Duration::from_secs(60));
    let took = start.elapsed();
    stopper.join().unwrap();
    assert_eq!(r.answer, Answer::Cancelled);
    assert!(took < Duration::from_secs(5), "took {took:?}");
    // While stopped, a query is cancelled without running.
    assert_eq!(
        s.query(&q("(assert true)", &[]), Duration::from_secs(5))
            .answer,
        Answer::Cancelled
    );
    stopped.store(false, Ordering::SeqCst);
    assert_eq!(
        s.query(&q("(assert true)", &[]), Duration::from_secs(5))
            .answer,
        Answer::Sat
    );
}

/// z3 can crash when its own timeout cancels a check-sat: a death once the timeout has come
/// is that timeout; a death before it is an internal unknown.
#[test]
fn a_death_after_the_timeout_is_a_timeout_and_before_it_is_unknown() {
    let mut s = Solver::start(&fake_solver("death")).expect("the fake solver starts");
    // The fake dies 400 ms into check-sat, past the 100 ms timeout and before the watchdog.
    let r = s.query(
        &q("; MODE-die-late\n(assert true)", &[]),
        Duration::from_millis(100),
    );
    assert_eq!(r.answer, Answer::Timeout, "{r:?}");
    let r = s.query(&q("; MODE-die\n(assert true)", &[]), Duration::from_secs(5));
    assert_eq!(
        r.answer,
        Answer::Unknown("internal: the solver died".into()),
        "{r:?}"
    );
    // Each death replaces the process.
    let r = s.query(&q("(assert true)", &[]), Duration::from_secs(5));
    assert_eq!(r.answer, Answer::Sat);
    assert_eq!(s.starts(), 3);
}
