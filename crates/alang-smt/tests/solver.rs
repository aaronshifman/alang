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
    s.query(
        &q("(declare-const x Int) (assert (= x 1))", &[]),
        Duration::from_secs(5),
    );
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
