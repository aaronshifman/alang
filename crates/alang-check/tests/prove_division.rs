//! Division under definedness (A1, S-6): each `/` and `%` site's obligation decides whether
//! a property is attempted. Every declined case is cross-checked by running it: it faults.

mod common;

use std::time::Duration;

use alang_check::ProofStatus;
use alang_check::prove::{ProveConfig, attempt_one, prove_one};
use alang_smt::{Answer, Solver, encode, mono, query};
use alang_store::Codebase;
use common::{cb, cfg};

#[test]
fn a_division_whose_divisor_can_be_zero_is_not_attempted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // The let's value is evaluated (strictly) even though its binder is unused.
    let mut c = cb("(law div-ok (fn (n) (let ((x (/ 1 n))) true)))");
    declined_at(&mut c, "div-ok", "div-ok");
    assert_eq!(prove_one(&mut c, "div-ok", cfg()).solver, None);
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

/// Asserts `name` is not attempted because its obligation is `sat`: a real zero divisor, not
/// a timeout or an undecided query, at a path starting with `at`. Returns the reason.
fn declined_at(c: &mut Codebase, name: &str, at: &str) -> String {
    let reason = declined(c, name, cfg());
    assert!(
        reason.starts_with(&format!("possible division by zero at {at}")),
        "{name}: {reason}"
    );
    assert!(!reason.contains(" (the solver "), "{name}: {reason}");
    reason
}

/// The reason `name` is not attempted for, under `cfg`: the attempt alone, since sampling
/// would fail most of these first (they divide by zero), and `check` then does not attempt them.
fn declined(c: &mut Codebase, name: &str, cfg: ProveConfig) -> String {
    let p = attempt_one(c, name, cfg);
    assert_eq!(p.status, ProofStatus::NotAttempted, "{name}: {p:?}");
    p.reason.unwrap()
}

/// Each of law `name`'s definedness obligations' answers, in site order, with a generous
/// budget each.
fn obligation_answers(c: &mut Codebase, name: &str) -> Vec<Answer> {
    let spec = alang_smt::test_solver().expect("a solver");
    alang_smt::on_stack(move || {
        let p = c
            .props()
            .unwrap()
            .into_iter()
            .find(|p| p.name == name)
            .unwrap();
        let prog = mono::property(c, p.member, &p.name, None).unwrap_or_else(|n| panic!("{n:?}"));
        let enc = encode::encode(&prog, Default::default());
        let mut s = Solver::start(&spec).unwrap();
        query::definedness(&prog, &enc)
            .iter()
            .map(|o| {
                assert!(!o.query.script.contains("define-fun-rec"));
                assert!(!o.query.script.contains("define-funs-rec"));
                s.query(&o.query, Duration::from_secs(60)).answer
            })
            .collect()
    })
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
    assert_eq!(
        obligation_answers(&mut c, "div-mod"),
        [Answer::Unsat, Answer::Unsat]
    );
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
    declined_at(&mut c, "raw-div", "raw-div");
    assert!(faults(&c, "((fn (a b) (eq (/ a b) (/ a b))) 5 0)"));
    // the divisor is a callee's result that is never 0 (abs never returns -1)
    assert_eq!(
        obligation_answers(&mut c, "callee-divisor"),
        [Answer::Unsat, Answer::Unsat]
    );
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
    // gcd is recursive, so its obligation sees it uninterpreted: still unsat.
    assert!(
        obligation_answers(&mut c, "gcd-divides")
            .iter()
            .all(|a| *a == Answer::Unsat)
    );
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
    let reason = declined_at(&mut c, "in-divisor", "in-divisor/body/fn-body/");
    assert!(reason.ends_with(": (/ a (/ b 2))"), "{reason}");
    assert!(faults(&c, "((fn (a b) (/ a (/ b 2))) 7 1)"));
    // b > 2 keeps the inner divisor non-zero, but makes (/ 2 b) zero.
    let reason = declined_at(&mut c, "in-divisor-inner", "in-divisor-inner");
    assert!(reason.ends_with(": (/ a (/ 2 b))"), "{reason}");
    assert!(faults(&c, "((fn (a b) (/ a (/ 2 b))) 7 3)"));
    proved(&mut c, "in-divisor-ok");
    // The inner division of the dividend.
    let reason = declined_at(&mut c, "in-dividend", "in-dividend");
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
fn a_recursive_definition_made_inconsistent_by_a_zero_divisor_is_not_trusted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // In SMT 1/0 = -1, so f's definition says f(0) = (not f(0)): inconsistent, which would make
    // every obligation over it vacuously unsat. The obligation leaves f uninterpreted.
    let mut c = cb("(def f (fn (x) (if (eq x 0) (if (eq (/ 1 (+ x (* 0 (if (eq x 0) 0 (if (f 0) 1 1))))) -1) (not (f x)) true) true)))
(assume-total f)
(law l1 (fn (a) (f a)))");
    assert_eq!(obligation_answers(&mut c, "l1"), [Answer::Sat]);
    declined_at(&mut c, "l1", "f");
    assert!(faults(&c, "(f 0)"));
}

#[test]
fn an_obligation_out_of_time_says_so() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // The last division's divisor is always 0, but it is reached only if the 63-bit div/mod
    // identity fails, which it never does: unsat, and too hard for a short budget.
    let mut c = cb(
        "(law hard (fn (a b) (if (eq b 0) true (if (eq (+ (* (/ a b) b) (% a b)) a) true (eq (/ a (- a a)) 0)))))",
    );
    let reason = declined(
        &mut c,
        "hard",
        ProveConfig {
            time: Duration::from_millis(600),
            ..cfg()
        },
    );
    assert!(
        reason.starts_with("possible division by zero at hard/")
            && reason.ends_with(": (/ a (- a a)) (the solver ran out of time)"),
        "{reason}"
    );
}

#[test]
fn a_division_guarded_only_by_its_own_requires_is_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def per (fn (n) (/ 100 n)))
(spec per : (-> Int Int)
  (requires nonzero (fn (n) (not (eq n 0))))
  (prop bounded (fn (n) (<= (per n) 100))))");
    let p = prove_one(&mut c, "per/bounded", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

/// `per` and its requires, for the call obligation tests (V5.1 item 3).
const PER: &str = "(def per (fn (n) (/ 100 n)))
(spec per : (-> Int Int)
  (requires nonzero (fn (n) (not (eq n 0)))))";

#[test]
fn a_call_that_breaks_the_requires_keeps_it_not_attempted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // The law calls `per` at 0 behind the guard's back: the assumption would be unsound.
    let mut c = cb(&format!(
        "{PER}\n(law at (fn (n) (eq (per (- n n)) (per 0))))"
    ));
    let why = declined(&mut c, "at", cfg());
    assert!(why.starts_with("a call may break per/nonzero at"), "{why}");
    assert!(faults(&c, "(per 0)"));
}

#[test]
fn a_recursive_call_that_breaks_the_requires_is_caught() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(def down (fn (n) (if (< n 1) 0 (+ (/ 10 n) (down (- n 1))))))
(assume-total down)
(spec down : (-> Int Int)
  (requires pos (fn (n) (> n 0)))
  (prop nonneg (fn (n) (>= (down n) 0))))
(def safe (fn (n) (if (< n 2) 0 (+ (/ 10 n) (safe (- n 1))))))
(assume-total safe)
(spec safe : (-> Int Int)
  (requires pos (fn (n) (> n 0)))
  (prop base (fn (n) (if (< n 2) (eq (safe n) 0) true))))",
    );
    // down's division is safe under `pos`, but its recursive call (down 0), at n = 1, breaks
    // `pos`.
    let why = declined(&mut c, "down/nonneg", cfg());
    assert!(why.starts_with("a call may break down/pos at"), "{why}");
    // safe calls (safe (- n 1)) only when n >= 2, so `pos` holds at every call. (A prop
    // needing no induction: z3 times out on `nonneg` over this Int recursion.)
    let p = prove_one(&mut c, "safe/base", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn a_requires_row_outside_the_fragment_is_not_assumed() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // V5.1 item 3: `short` uses a String builtin, so `per`'s obligations are posed without
    // it, as before item 3; its own guard keeps the division safe.
    let mut c = cb("(def per (fn (n) (if (eq n 0) 0 (/ 100 n))))
(spec per : (-> Int Int)
  (requires short (fn (n) (eq (string-length \"ab\") 2))))
(law l (fn (n) (<= (per n) 100)))");
    let p = prove_one(&mut c, "l", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn identical_lambdas_calling_a_function_with_requires_are_still_checked() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // The two literals lift to one shared lambda (V5.1 P-1), whose call is still checked.
    let mut c = cb(&format!(
        "{PER}
(def app (fn (f x) (f x)))
(law twice (fn (n) (eq (app (fn (k) (per (- k k))) n) (app (fn (k) (per (- k k))) n))))"
    ));
    let why = declined(&mut c, "twice", cfg());
    assert!(why.starts_with("a call may break per/nonzero at"), "{why}");
}

#[test]
fn calls_in_lambdas_and_specialised_copies_are_checked_against_the_requires() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{PER}
(def app (fn (f x) (f x)))
(law in-lambda (fn (n) (eq (app (fn (k) (per (- k k))) n) 0)))
(law in-copy (fn (n) (eq (app per (- n n)) 0)))
(law lambda-ok (fn (n) (<= (app (fn (k) (if (eq k 0) 0 (per k))) n) 100)))"
    ));
    let why = declined(&mut c, "in-lambda", cfg());
    assert!(why.starts_with("a call may break per/nonzero at"), "{why}");
    // A copy of `app` specialised for `per` calls it at whatever `app` is passed.
    let why = declined(&mut c, "in-copy", cfg());
    assert!(why.starts_with("a call may break per/nonzero at"), "{why}");
    // A lambda's call is checked over the lambda's own parameter, so it guards it itself.
    let p = prove_one(&mut c, "lambda-ok", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn calls_in_letrec_members_are_checked_against_the_requires() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // LR1: a letrec member is lifted to its own instance, and its call of `per` is checked
    // over that instance's parameters, as a lambda's is.
    let mut c = cb(&format!(
        "{PER}
(def walk (fn (k) (letrec ((go (fn (j) (per (- j 1))))) (go k))))
(law bad (fn (k) (if (eq k 1) (eq (walk k) (walk k)) true)))
(def step (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0)
  ((Cons y r) (+ (if (eq y 0) 0 (per y)) (go r))))))) (go xs))))
(law good (fn (xs) (eq (step xs) (step xs))))
(law local (fn (k) (<= (letrec ((f (fn (m) (if (eq m 0) 0 (per m))))) (f k)) 100)))"
    ));
    // (walk 1) calls (per 0).
    let why = declined(&mut c, "bad", cfg());
    assert!(
        why.starts_with("a call may break per/nonzero at walk/"),
        "{why}"
    );
    assert!(faults(&c, "(walk 1)"));
    for l in ["good", "local"] {
        let p = prove_one(&mut c, l, cfg());
        assert_eq!(p.status, ProofStatus::Proved, "{l}: {p:?}");
    }
}

/// Whether evaluating `src` faults with an invalid `int->char`.
fn bad_char(c: &Codebase, src: &str) -> bool {
    match alang_interp::eval(c, src, &Default::default()) {
        Ok(v) => panic!("{src} evaluates to {:?}", v.outcome),
        Err(ds) => ds.iter().any(|d| d.code == "eval.invalid_char"),
    }
}

#[test]
fn int_to_char_is_proved_where_guarded_and_declined_where_not() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(law round (fn (n) (if (if (>= n 0) (< n 55296) false) (eq (char->int (int->char n)) n) true)))
(law raw (fn (n) (eq (int->char n) (int->char n))))
(law surrogate (fn (n) (if (if (>= n 55296) (<= n 57343) false) (eq (int->char n) #\\a) true)))
(law high (fn (n) (if (> n 1114111) (eq (int->char n) #\\a) true)))
(law top (fn (n) (if (if (> n 57343) (<= n 1114111) false) (eq (char->int (int->char n)) n) true)))
(def code (fn (c) (int->char (char->int c))))
(law via-char (fn (c) (eq (code c) c)))");
    proved(&mut c, "round");
    proved(&mut c, "top");
    proved(&mut c, "via-char");
    for (law, run) in [
        ("raw", "(int->char -1)"),
        ("surrogate", "(int->char 55296)"),
        ("high", "(int->char 1114112)"),
    ] {
        let why = declined(&mut c, law, cfg());
        assert!(
            why.starts_with(&format!("possible invalid int->char at {law}")),
            "{why}"
        );
        assert!(!why.contains(" (the solver "), "{law}: {why}");
        assert!(bad_char(&c, run), "{run}");
    }
}

#[test]
fn an_int_to_char_guarded_only_by_its_own_requires_is_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // V5.1 items 1 and 3: the rows are assumed in `to-c`'s own obligation, and the law's call
    // meets them.
    let mut c = cb("(def to-c (fn (n) (int->char n)))
(spec to-c : (-> Int Char)
  (requires nonneg (fn (n) (>= n 0)))
  (requires low (fn (n) (< n 55296)))
  (prop back (fn (n) (eq (char->int (to-c n)) n))))
(law bad (fn (n) (eq (to-c (- n 1)) (to-c (- n 1)))))");
    proved(&mut c, "to-c/back");
    let why = declined(&mut c, "bad", cfg());
    assert!(why.starts_with("a call may break to-c/"), "{why}");
}
