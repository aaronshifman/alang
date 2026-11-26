//! Proving properties with the solver (V5): proofs, refutations with replayed counterexamples,
//! mismatches, and the statuses of properties that are not proved.

use std::time::Duration;

use alang_check::ProofStatus;
use alang_check::prove::{ProveConfig, prove_one};
use alang_store::Codebase;

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))
(def abs (fn (n) (if (< n 0) (- 0 n) n)))
(def max (fn (a b) (if (< a b) b a)))";

fn cb(extra: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    if !extra.is_empty() {
        c.define(extra).unwrap_or_else(|d| panic!("{d:?}"));
    }
    c
}

fn cfg() -> ProveConfig {
    ProveConfig {
        time: Duration::from_secs(20),
        ..ProveConfig::default()
    }
}

#[test]
fn abs_and_max_laws_are_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(law max-ge (fn (a b) (if (>= (max a b) a) (>= (max a b) b) false)))
(law max-comm (fn (a b) (eq (max a b) (max b a))))
(law abs-bound (fn (n) (if (> n -4611686018427387904) (>= (abs n) 0) true)))",
    );
    for l in ["max-ge", "max-comm", "abs-bound"] {
        let p = prove_one(&mut c, l, cfg());
        assert_eq!(p.status, ProofStatus::Proved, "{l}: {p:?}");
        assert_eq!(p.method.as_deref(), Some("smt"));
        let solver = p.solver.as_deref().unwrap();
        assert!(
            solver.starts_with("z3 ") || solver.starts_with("cvc5 "),
            "{solver}"
        );
        assert!(p.assumptions.is_empty());
        assert_eq!(p.reason, None);
    }
}

#[test]
fn a_spec_property_is_proved_against_its_implementation() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(spec max : (-> Int Int Int) (prop upper (fn (a b) (>= (max a b) a))))");
    let p = prove_one(&mut c, "max/upper", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn a_false_law_is_refuted_with_a_replayed_shrunk_pasteable_counterexample() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // abs wraps at INT_MIN: sampling rarely finds it, the solver does.
    let mut c = cb("(law abs-nonneg (fn (n) (>= (abs n) 0)))");
    let p = prove_one(&mut c, "abs-nonneg", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    assert_eq!(p.method.as_deref(), Some("smt"));
    let rs = alang_check::cached(&c, "abs-nonneg").unwrap();
    assert_eq!(rs[0].status, alang_check::Status::Failed);
    assert_eq!(rs[0].fault, None);
    assert_eq!(
        rs[0].counterexample.as_deref(),
        Some(&["-4611686018427387904".to_string()][..])
    );
    // pasteable: evaluating the law at the counterexample gives false
    let v =
        alang_interp::eval(&c, "(>= (abs -4611686018427387904) 0)", &Default::default()).unwrap();
    assert_eq!(v.outcome, alang_interp::EvalOutcome::Value("false".into()));
    // and it is remembered: a plain check fails it again at once.
    let rs = alang_check::check(
        &mut c,
        &alang_check::Scope::Named("abs-nonneg".into()),
        &alang_check::CheckConfig {
            seed: alang_check::Seed::Fixed(1),
            ..Default::default()
        },
    )
    .unwrap();
    assert_eq!(rs[0].status, alang_check::Status::Failed);
    assert_eq!(rs[0].trials, 0, "the remembered counterexample ran first");
}

#[test]
fn a_refutation_is_shrunk() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // Any list of length 3 or more refutes it; the solver may pick a big one, shrinking finds
    // three zeros.
    let mut c = cb("(law short (fn (xs) (< (length xs) 3)))");
    let p = prove_one(&mut c, "short", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    let rs = alang_check::cached(&c, "short").unwrap();
    assert_eq!(
        rs[0].counterexample.as_deref(),
        Some(&["(Cons 0 (Cons 0 (Cons 0 (Nil))))".to_string()][..])
    );
}

#[test]
fn a_wrong_encoding_is_a_mismatch_not_a_proof_or_refutation() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let dir = std::env::temp_dir().join(format!(
        "alang-smt-dump-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let mut c = cb("(law add-comm (fn (a) (eq (+ a 1) (+ 1 a))))");
    // Without a dump directory, the message says how to get one.
    let p = prove_one(
        &mut c,
        "add-comm",
        ProveConfig {
            sabotage: true,
            ..cfg()
        },
    );
    assert_eq!(p.status, ProofStatus::Unknown, "{p:?}");
    let reason = p.reason.unwrap();
    assert!(
        reason.starts_with("the solver's counterexample (a = ")
            && reason.contains(
                ") passes when run, so the SMT encoding is wrong (an alang bug); proof abandoned"
            ),
        "{reason}"
    );
    // The mismatch's ALANG_SMT_DUMP setting (here, the config's override): the query is saved.
    if !std::env::var_os("ALANG_SMT_DUMP").is_some_and(|d| !d.is_empty()) {
        assert!(
            reason.ends_with("; set ALANG_SMT_DUMP=DIR to save it"),
            "{reason}"
        );
    }
    let p = prove_one(
        &mut c,
        "add-comm",
        ProveConfig {
            sabotage: true,
            dump: Some(dir.clone()),
            ..cfg()
        },
    );
    assert_eq!(p.status, ProofStatus::Unknown, "{p:?}");
    let reason = p.reason.unwrap();
    let (_, saved) = reason
        .split_once("; SMT saved to ")
        .unwrap_or_else(|| panic!("{reason}"));
    let path = std::path::Path::new(saved);
    assert_eq!(path.parent(), Some(dir.as_path()));
    let name = path.file_name().unwrap().to_str().unwrap();
    assert!(
        name.starts_with("add-comm-") && name.ends_with(".smt2"),
        "{name}"
    );
    let text = std::fs::read_to_string(path).unwrap();
    assert!(text.contains("(declare-const |x0| "), "{text}");
    assert!(text.contains("(assert (not (|prop| |x0|)))"), "{text}");
    assert!(text.contains("(check-sat)"), "{text}");
    assert!(text.contains("; |x0| = "), "{text}");
    // Nothing was recorded: a mismatch is never cached.
    let rs = alang_check::cached(&c, "add-comm").unwrap();
    assert_eq!(rs[0].status, alang_check::Status::Unchecked);
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_dump_name_replaces_slashes_and_dots() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("alang-smt-dump-spec-{}", std::process::id()));
    let mut c = cb("(def geo.inc (fn (n) (+ n 1)))
(spec geo.inc : (-> Int Int) (prop grows (fn (n) (eq (geo.inc n) (+ 1 n)))))");
    let p = prove_one(
        &mut c,
        "geo.inc/grows",
        ProveConfig {
            sabotage: true,
            dump: Some(dir.clone()),
            ..cfg()
        },
    );
    assert_eq!(p.status, ProofStatus::Unknown, "{p:?}");
    let reason = p.reason.unwrap();
    // A spec row's input names come from its prop's `fn`.
    assert!(
        reason.starts_with("the solver's counterexample (n = "),
        "{reason}"
    );
    let (_, saved) = reason.split_once("; SMT saved to ").unwrap();
    let name = std::path::Path::new(saved)
        .file_name()
        .unwrap()
        .to_str()
        .unwrap();
    assert!(name.starts_with("geo_inc_grows-"), "{name}");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn without_a_solver_the_status_is_no_solver() {
    let mut c = cb("(law max-comm (fn (a b) (eq (max a b) (max b a))))");
    let p = prove_one(
        &mut c,
        "max-comm",
        ProveConfig {
            solver: Some("/nonexistent/z3".into()),
            ..cfg()
        },
    );
    assert_eq!(p.status, ProofStatus::NoSolver, "{p:?}");
    let reason = p.reason.unwrap();
    assert!(reason.starts_with("no SMT solver: "), "{reason}");
    assert!(reason.contains("/nonexistent/z3"), "{reason}");
    assert!(
        reason.ends_with(
            "; install z3 (`mise install`, or `brew install z3`) or set ALANG_SMT to its path"
        ),
        "{reason}"
    );
    let p = prove_one(
        &mut c,
        "max-comm",
        ProveConfig {
            solver: Some("none".into()),
            ..cfg()
        },
    );
    assert_eq!(p.status, ProofStatus::NoSolver);
    assert_eq!(p.reason.as_deref(), Some("no SMT solver: ALANG_SMT=none"));
}

#[test]
fn outside_the_fragment_the_status_is_not_attempted() {
    // No solver is started for it, so this needs none.
    let mut c = cb("(law len-pos (fn (s) (>= (string-length s) 0)))");
    let p = prove_one(
        &mut c,
        "len-pos",
        ProveConfig {
            solver: Some("/nonexistent/z3".into()),
            ..cfg()
        },
    );
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert!(
        p.reason
            .as_deref()
            .unwrap()
            .starts_with("uses String in len-pos"),
        "{p:?}"
    );
    assert_eq!(p.solver, None);
}

#[test]
fn chars_and_examples_go_through_the_solver() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(law not-z (fn (c) (not (eq c #\\z))))
(law code-bound (fn (c) (<= (char->int c) 1114111)))
(law max-ex (eq (max 1 2) 2))");
    // Every model input is a valid Char, so the bound holds.
    let p = prove_one(&mut c, "code-bound", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    let p = prove_one(&mut c, "max-ex", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    let p = prove_one(&mut c, "not-z", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    let rs = alang_check::cached(&c, "not-z").unwrap();
    assert_eq!(
        rs[0].counterexample.as_deref(),
        Some(&["#\\z".to_string()][..])
    );
}

#[test]
fn a_call_out_of_time_is_a_timeout() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(law max-comm (fn (a b) (eq (max a b) (max b a))))");
    let p = prove_one(
        &mut c,
        "max-comm",
        ProveConfig {
            time: Duration::ZERO,
            ..cfg()
        },
    );
    assert_eq!(p.status, ProofStatus::Timeout, "{p:?}");
    assert_eq!(p.reason.as_deref(), Some("out of time for this call"));
}

#[test]
fn a_division_whose_divisor_can_be_zero_is_not_attempted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // The let's value is evaluated (strictly) even though its binder is unused.
    let mut c = cb("(law div-ok (fn (n) (let ((x (/ 1 n))) true)))");
    let p = prove_one(&mut c, "div-ok", cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert!(
        p.reason
            .as_deref()
            .unwrap()
            .starts_with("possible division by zero at div-ok"),
        "{p:?}"
    );
    assert_eq!(p.solver, None);
    // and running it there does fault
    assert!(faults(&c, "((fn (n) (let ((x (/ 1 n))) true)) 0)"));
}

/// Whether evaluating `src` faults with a division by zero.
fn faults(c: &Codebase, src: &str) -> bool {
    match alang_interp::eval(c, src, &Default::default()) {
        Ok(v) => panic!("{src} evaluates to {:?}", v.outcome),
        Err(ds) => ds.iter().any(|d| d.code == "eval.div_by_zero"),
    }
}

/// The reason `name` is not attempted for: asserts it is a possible division by zero at a
/// path starting with `at`.
fn declined_at(c: &mut Codebase, name: &str, at: &str) {
    let p = prove_one(c, name, cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted, "{name}: {p:?}");
    let reason = p.reason.as_deref().unwrap();
    assert!(
        reason.starts_with(&format!("possible division by zero at {at}")),
        "{name}: {reason}"
    );
}

fn proved(c: &mut Codebase, name: &str) {
    let p = prove_one(c, name, cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{name}: {p:?}");
}

const GCD: &str = "(def gcd (fn (a b) (if (eq b 0) (abs a) (gcd b (% a b)))))
(assume-total gcd)";

#[test]
fn guarded_division_is_proved_and_unguarded_is_not_attempted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(law div-mod (fn (a b) (if (eq b 0) true (eq (+ (* (/ a b) b) (% a b)) a))))
(law rem-bound (fn (a b) (if (> b 0) (if (<= (% a b) (- b 1)) (>= (% a b) (- 0 (- b 1))) false) true)))
(law raw-div (fn (a b) (eq (/ a b) (/ a b))))
(law callee-divisor (fn (a) (eq (/ a (+ (abs a) 1)) (/ a (+ (abs a) 1)))))");
    // div-mod's divisions are safe, so it reaches the plain query, but the solver can't prove the
    // 63-bit identity (z3 5.4.1 times out after 60 s), so its status is left open.
    let p = prove_one(
        &mut c,
        "div-mod",
        ProveConfig {
            time: Duration::from_secs(2),
            ..cfg()
        },
    );
    assert_ne!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert_ne!(p.status, ProofStatus::Refuted, "{p:?}");
    let p = prove_one(&mut c, "rem-bound", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    let p = prove_one(&mut c, "raw-div", cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted);
    assert!(
        p.reason
            .as_deref()
            .unwrap()
            .starts_with("possible division by zero at raw-div"),
        "{p:?}"
    );
    assert!(faults(&c, "((fn (a b) (eq (/ a b) (/ a b))) 5 0)"));
    // the divisor is a callee's result that is never 0 (abs never returns -1)
    assert_eq!(
        prove_one(&mut c, "callee-divisor", cfg()).status,
        ProofStatus::Proved
    );
}

#[test]
fn std_gcd_laws_are_attempted_and_proved_assuming_total() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{GCD}
(law gcd-zero (fn (a) (eq (gcd a 0) (abs a))))
(law gcd-divides (fn (a b) (let ((g (gcd a b))) (if (eq g 0) true (eq (% b g) (% b g))))))"
    ));
    let p = prove_one(&mut c, "gcd-zero", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.assumptions, ["gcd"]);
    // the % sites in gcd's body and in the law are both safe
    let p = prove_one(&mut c, "gcd-divides", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn nested_divisions_are_each_checked() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(law in-divisor (fn (a b) (eq (/ a (/ b 2)) (/ a (/ b 2)))))
(law in-divisor-inner (fn (a b) (if (> b 2) (eq (/ a (/ 2 b)) 0) true)))
(law in-divisor-ok (fn (a b) (if (> b 1) (eq (/ a (/ b 2)) (/ a (/ b 2))) true)))
(law in-dividend (fn (a b) (eq (/ (/ a b) 2) (/ (/ a b) 2))))
(law in-dividend-ok (fn (a b) (if (eq b 0) true (eq (/ (/ a b) 2) (/ (/ a b) 2)))))",
    );
    // (/ b 2) is 0 for b in -1..=1: the outer division is the unsafe one.
    declined_at(&mut c, "in-divisor", "in-divisor/body/fn-body/");
    let reason = prove_one(&mut c, "in-divisor", cfg()).reason.unwrap();
    assert!(reason.ends_with(": (/ a (/ b 2))"), "{reason}");
    assert!(faults(&c, "((fn (a b) (/ a (/ b 2))) 7 1)"));
    // b > 2 keeps the inner divisor non-zero, but makes (/ 2 b) zero.
    declined_at(&mut c, "in-divisor-inner", "in-divisor-inner");
    let reason = prove_one(&mut c, "in-divisor-inner", cfg()).reason.unwrap();
    assert!(reason.ends_with(": (/ a (/ 2 b))"), "{reason}");
    assert!(faults(&c, "((fn (a b) (/ a (/ 2 b))) 7 3)"));
    proved(&mut c, "in-divisor-ok");
    // The inner division of the dividend.
    declined_at(&mut c, "in-dividend", "in-dividend");
    let reason = prove_one(&mut c, "in-dividend", cfg()).reason.unwrap();
    assert!(reason.ends_with(": (/ a b)"), "{reason}");
    proved(&mut c, "in-dividend-ok");
}

#[test]
fn a_let_bound_divisor_is_followed_and_a_later_guard_does_not_help() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(law let-ok (fn (a b) (let ((d (- b 1))) (if (eq d 0) true (eq (/ a d) (/ a d))))))
(law let-wrong-guard (fn (a b) (let ((d (- b 1))) (if (eq b 0) true (eq (/ a d) (/ a d))))))
(law guard-too-late (fn (a b) (let ((q (/ a b))) (if (eq b 0) true (eq q q)))))
(law let-chain (fn (a b) (let ((d (* b b)) (e (+ d 1))) (if (< d 0) true (eq (% a e) (% a e))))))",
    );
    proved(&mut c, "let-ok");
    // d is 0 at b = 1, which the guard on b lets through.
    declined_at(&mut c, "let-wrong-guard", "let-wrong-guard");
    assert!(faults(
        &c,
        "((fn (a b) (let ((d (- b 1))) (if (eq b 0) true (eq (/ a d) (/ a d))))) 5 1)"
    ));
    // The guard comes after the division.
    declined_at(&mut c, "guard-too-late", "guard-too-late");
    assert!(faults(
        &c,
        "((fn (a b) (let ((q (/ a b))) (if (eq b 0) true (eq q q)))) 5 0)"
    ));
    // (* b b) wraps, so d can be -1 and then e is 0; the guard d < 0 rules that out, and
    // d = INT_MAX wraps e to INT_MIN, not 0. The second binder sees the first.
    proved(&mut c, "let-chain");
}

#[test]
fn match_scrutinees_binders_and_arm_tests_are_followed() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(law in-scrutinee (fn (a b) (match (/ a b) (0 true) (_ true))))
(law arm-test (fn (a b) (match b (0 true) (_ (eq (/ a b) (/ a b))))))
(law arm-binder (fn (a xs) (match xs ((Cons d _) (if (eq d 0) true (eq (% a d) (% a d)))) (_ true))))
(law arm-binder-unguarded (fn (a xs) (match xs ((Nil) true) ((Cons d _) (eq (% a d) (% a d))))))
(law nested-pattern (fn (a xs) (match xs ((Cons 0 _) true) ((Cons d (Nil)) (eq (/ a d) (/ a d))) (_ true))))
(law nested-pattern-gap (fn (a xs) (match xs ((Cons 0 (Nil)) true) ((Cons d _) (eq (/ a d) (/ a d))) (_ true))))",
    );
    declined_at(&mut c, "in-scrutinee", "in-scrutinee");
    assert!(faults(
        &c,
        "((fn (a b) (match (/ a b) (0 true) (_ true))) 1 0)"
    ));
    proved(&mut c, "arm-test");
    proved(&mut c, "arm-binder");
    declined_at(&mut c, "arm-binder-unguarded", "arm-binder-unguarded");
    assert!(faults(
        &c,
        "((fn (a xs) (match xs ((Nil) true) ((Cons d _) (eq (% a d) (% a d))))) 1 (Cons 0 (Nil)))"
    ));
    proved(&mut c, "nested-pattern");
    // (Cons 0 (Cons 1 (Nil))) skips the first arm and divides by 0.
    declined_at(&mut c, "nested-pattern-gap", "nested-pattern-gap");
    assert!(faults(
        &c,
        "((fn (a xs) (match xs ((Cons 0 (Nil)) true) ((Cons d _) (eq (/ a d) (/ a d))) (_ true))) 1 (Cons 0 (Cons 1 (Nil))))"
    ));
}

#[test]
fn call_arguments_and_callee_bodies_are_checked() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def div-by (fn (a b) (/ a b)))
(def safe-div (fn (a b) (if (eq b 0) 0 (/ a b))))
(def div-pos (fn (a b) (if (> b 0) (/ a b) (div-by a (+ b 1)))))
(law in-argument (fn (a b) (>= (max (/ a b) 0) 0)))
(law in-argument-ok (fn (a b) (if (eq b 0) true (>= (max (/ a b) 0) 0))))
(law in-callee (fn (a) (eq (div-by a 2) (div-by a 2))))
(law safe-callee (fn (a) (eq (safe-div a 0) 0)))
(law callee-of-callee (fn (a b) (eq (div-pos a b) (div-pos a b))))");
    declined_at(&mut c, "in-argument", "in-argument");
    assert!(faults(&c, "((fn (a b) (>= (max (/ a b) 0) 0)) 1 0)"));
    proved(&mut c, "in-argument-ok");
    // A callee's sites are checked over all its parameters, so a callee whose safety rests on
    // its callers is declined (A1 accepts this).
    declined_at(&mut c, "in-callee", "div-by");
    proved(&mut c, "safe-callee");
    // div-by is called with b + 1, but div-by's own site is checked over every b.
    declined_at(&mut c, "callee-of-callee", "div-by");
    assert!(faults(&c, "(div-pos 1 -1)"));
}

#[test]
fn each_instance_of_a_polymorphic_callee_has_its_own_sites() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // At (E Bool) the Int arm, and its division, are dead.
    let mut c = cb(
        "(data (E t) (EI : (-> Int (E Int))) (EB : (-> Bool (E Bool))))
(def ediv : (forall (t) (-> (E t) Int Int)) (fn (e d) (match e ((EI n) (/ n d)) ((EB _) 0))))
(def pdiv (fn (x d) (if (eq d 0) 0 (/ 10 d))))
(law bool-only (fn (b d) (eq (ediv (EB b) d) 0)))
(law both (fn (b n d) (eq (+ (ediv (EB b) d) (ediv (EI n) d)) (+ 0 (ediv (EI n) d)))))
(law two-safe (fn (d) (eq (pdiv 1 d) (pdiv true d))))",
    );
    proved(&mut c, "bool-only");
    declined_at(&mut c, "both", "ediv");
    assert!(faults(&c, "(ediv (EI 3) 0)"));
    proved(&mut c, "two-safe");
}

#[test]
fn caf_divisions_are_checked_with_no_parameters() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def k0 (- 1 1))
(def kd (/ 10 k0))
(def k2 (/ 10 (+ k0 2)))
(law caf-zero (fn (a) (eq (+ a kd) (+ kd a))))
(law caf-ok (fn (a) (eq (+ a k2) (+ 5 a))))");
    declined_at(&mut c, "caf-zero", "kd");
    assert!(faults(&c, "kd"));
    proved(&mut c, "caf-ok");
}

#[test]
fn chars_inside_data_are_valid_in_models() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(law head-bound (fn (cs) (match cs ((Cons c _) (<= (char->int c) 1114111)) (_ true))))
(law head-not-z (fn (cs) (match cs ((Cons #\\z _) false) (_ true))))",
    );
    let p = prove_one(&mut c, "head-bound", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    let p = prove_one(&mut c, "head-not-z", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    let rs = alang_check::cached(&c, "head-not-z").unwrap();
    assert_eq!(
        rs[0].counterexample.as_deref(),
        Some(&["(Cons #\\z (Nil))".to_string()][..])
    );
}

#[test]
fn each_spec_row_names_its_own_inputs() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def plus (fn (a b) (+ a b)))
(spec plus : (-> Int Int Int)
  (prop right-one (fn (n) (eq (plus n 1) (+ 1 n))))
  (prop comm (fn (m k) (eq (plus m k) (plus k m)))))");
    let sabotaged = || ProveConfig {
        sabotage: true,
        ..cfg()
    };
    let p = prove_one(&mut c, "plus/right-one", sabotaged());
    assert_eq!(p.status, ProofStatus::Unknown, "{p:?}");
    let reason = p.reason.unwrap();
    assert!(
        reason.starts_with("the solver's counterexample (n = "),
        "{reason}"
    );
    let p = prove_one(&mut c, "plus/comm", sabotaged());
    assert_eq!(p.status, ProofStatus::Unknown, "{p:?}");
    let reason = p.reason.unwrap();
    assert!(
        reason.starts_with("the solver's counterexample (m = "),
        "{reason}"
    );
    assert!(reason.contains(", k = "), "{reason}");
}

#[test]
fn an_implementation_that_breaks_its_spec_is_refuted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def bad-max (fn (a b) a))
(spec bad-max : (-> Int Int Int) (prop upper (fn (a b) (>= (bad-max a b) b))))");
    let p = prove_one(&mut c, "bad-max/upper", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    let rs = alang_check::cached(&c, "bad-max/upper").unwrap();
    assert_eq!(rs[0].status, alang_check::Status::Failed);
    let cx = rs[0].counterexample.as_ref().unwrap();
    assert_eq!(cx.len(), 2);
    // pasteable: the implementation fails the property there
    let v = alang_interp::eval(
        &c,
        &format!("(>= (bad-max {} {}) {})", cx[0], cx[1], cx[1]),
        &Default::default(),
    )
    .unwrap();
    assert_eq!(v.outcome, alang_interp::EvalOutcome::Value("false".into()));
}
