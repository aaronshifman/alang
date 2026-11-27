//! Modular proofs (V6 A6–A8, A10): a caller is proved against its callees' proved props, used
//! as axioms, and falls back to inlining them (V5) when that fails.

mod common;

use std::time::{Duration, Instant};

use alang_check::prove::{ProveConfig, prove_one};
use alang_check::{CheckConfig, ProofStatus, Scope, Status, check};
use alang_interp::{Config, Halt};
use alang_store::{Codebase, MemberRef};
use common::{cb, cfg};

const SPECS: &str = "(spec append : (forall (a) (-> (List a) (List a) (List a)))
  (prop len-sum (fn (xs ys) (eq (length (append xs ys)) (+ (length xs) (length ys))))))
(def rev (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev r) (Cons x (Nil)))))))
(spec rev : (forall (a) (-> (List a) (List a))) (prop len (fn (xs) (eq (length (rev xs)) (length xs)))))";

/// Two seconds, for an attempt whose outcome does not matter.
fn short() -> ProveConfig {
    ProveConfig {
        time: Duration::from_secs(2),
        ..cfg()
    }
}

/// [`cfg`] with a minute: the modular attempt gets half of it (A7). rev/len's case `Cons` is
/// about a second in z3 alone; this only guards against a loaded machine.
fn generous() -> ProveConfig {
    ProveConfig {
        time: Duration::from_secs(60),
        ..cfg()
    }
}

fn member(c: &Codebase, name: &str) -> MemberRef {
    c.props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap()
        .member
}

#[test]
fn a_caller_is_proved_through_its_callees_interface() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(SPECS);
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(&mut c, "rev/len", generous());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["append"]);
    assert_eq!(p.method.as_deref(), Some("induction on xs"), "{p:?}");
    // Task 3 never stores a modular proof (Task 4 adds its table).
    let rev = c.current_member(alang_store::Kind::Term, "rev").unwrap();
    assert_eq!(c.proof_record(member(&c, "rev/len"), rev).unwrap(), None);
}

#[test]
fn a_modular_proof_reads_as_one() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(SPECS);
    prove_one(&mut c, "append/len-sum", cfg());
    let check_cfg = CheckConfig {
        time: Duration::from_secs(120),
        prove: Some(generous()),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("rev/len".into()), &check_cfg).unwrap();
    let r = rs.iter().find(|r| r.property == "rev/len").unwrap();
    assert_eq!(
        r.status_text(),
        "passed (proved by induction on xs, modular via append)",
        "{r:?}"
    );
}

#[test]
fn without_the_callees_proof_the_caller_is_inlined() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // append/len-sum never proved: no axiom, so rev/len is V5's attempt alone.
    let mut c = cb(SPECS);
    let p = prove_one(&mut c, "rev/len", short());
    assert!(p.callees.is_empty(), "{p:?}");
}

#[test]
fn an_unproved_prop_is_never_an_axiom() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `one` is false at 77777 but sampling passes it; it is never proved, so never an axiom.
    let mut c = cb("(def f (fn (x) (if (eq x 77777) 0 1)))
(spec f : (-> Int Int) (prop one (fn (x) (eq (f x) 1))))
(law uses-f (fn (x) (eq (f x) 1)))");
    // Its attempt refutes it, and a refutation is not a proof.
    assert_eq!(
        prove_one(&mut c, "f/one", cfg()).status,
        ProofStatus::Refuted
    );
    let p = prove_one(&mut c, "uses-f", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    assert!(p.callees.is_empty());
}

#[test]
fn a_too_weak_interface_falls_back_to_inlining() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{SPECS}
(def two (fn (x) (append (Cons x (Nil)) (Cons x (Nil)))))
(spec two : (-> Int (List Int)) (prop shape (fn (x) (eq (two x) (Cons x (Cons x (Nil)))))))"
    ));
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(&mut c, "two/shape", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert!(
        p.callees.is_empty(),
        "the method says it was inlined: {p:?}"
    );
}

#[test]
fn the_subject_is_never_abstracted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // Were `dbl` abstracted in `dbl/again`, `dbl/twice` would prove it as an axiom.
    let mut c = cb("(def dbl (fn (n) (+ n n)))
(spec dbl : (-> Int Int) (prop twice (fn (n) (eq (dbl n) (* 2 n))))
  (prop again (fn (n) (eq (dbl (dbl n)) (* 4 n)))))");
    assert_eq!(
        prove_one(&mut c, "dbl/twice", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(&mut c, "dbl/again", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert!(p.callees.is_empty(), "{p:?}");
}

#[test]
fn mutually_recursive_groups_are_never_abstracted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // The data comes first: `define` resolves a form's names in order. `ev-zero` would be
    // proved modularly by `ev?/zero` as an axiom, were `ev?` (in a group of two) abstracted.
    let mut c = cb("(data Nat (Z) (S Nat))
(def ev? (fn (n) (match n ((Z) true) ((S m) (od? m)))))
(def od? (fn (n) (match n ((Z) false) ((S m) (ev? m)))))
(spec ev? : (-> Nat Bool) (prop zero (fn (u) (ev? (Z)))) (prop two (fn (u) (ev? (S (S (Z)))))))
(law ev-zero (fn (u) (ev? (Z))))
(law ev-two (fn (u) (ev? (S (S (Z))))))");
    for n in ["ev?/zero", "ev?/two", "ev-zero", "ev-two"] {
        let p = prove_one(&mut c, n, cfg());
        assert_eq!(p.status, ProofStatus::Proved, "{n}: {p:?}");
        assert!(p.callees.is_empty(), "{n}: {p:?}");
    }
}

#[test]
fn a_char_axiom_holds_only_for_valid_chars() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `exact` holds of every valid Char; over all 21-bit vectors it is false (2^21 - 1 is
    // above 1114111), so an unguarded axiom would be inconsistent and "prove" anything.
    let mut c = cb("(def code (fn (c) (char->int c)))
(spec code : (-> Char Int)
  (prop exact (fn (c) (if (eq (code c) (char->int c)) (<= (code c) 1114111) false))))
(law code-small (fn (c) (< (code c) 1114112)))
(law code-zero (fn (c) (eq (code c) 0)))");
    assert_eq!(
        prove_one(&mut c, "code/exact", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(&mut c, "code-small", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["code"], "{p:?}");
    let p = prove_one(&mut c, "code-zero", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    assert!(p.callees.is_empty(), "{p:?}");
}

#[test]
fn a_halted_modular_attempt_is_cancelled_and_records_nothing() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(SPECS);
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    // Sampled first, without proving, so that the halt lands in the modular attempt's query.
    let plain = CheckConfig {
        time: Duration::from_secs(60),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("rev/len".into()), &plain).unwrap();
    assert_eq!(rs[0].status, Status::Passed, "{rs:#?}");
    let before = c.cache_rows().unwrap();
    let h = Halt::new();
    let later = h.clone();
    let halter = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_millis(500));
        later.request();
    });
    let slow = CheckConfig {
        time: Duration::from_secs(120),
        trial: Config {
            timeout: Duration::from_secs(30),
            halt: Some(h.clone()),
            ..CheckConfig::default().trial
        },
        prove: Some(ProveConfig {
            time: Duration::from_secs(60),
            solver: Some(alang_smt::test_slow_solver()),
            ..ProveConfig::default()
        }),
        ..CheckConfig::default()
    };
    let start = Instant::now();
    let rs = check(&mut c, &Scope::Named("rev/len".into()), &slow).unwrap();
    let took = start.elapsed();
    halter.join().unwrap();
    assert!(took < Duration::from_secs(10), "took {took:?}");
    let r = rs.iter().find(|r| r.property == "rev/len").unwrap();
    assert_eq!(r.status, Status::Passed, "{r:#?}");
    let proof = r.proof.as_ref().expect("an attempt was made");
    assert_eq!(
        (proof.status, proof.reason.as_deref()),
        (ProofStatus::Timeout, Some("cancelled")),
        "{proof:?}"
    );
    assert!(proof.callees.is_empty(), "{proof:?}");
    assert_eq!(c.cache_rows().unwrap(), before);
}

#[test]
fn a_model_of_a_too_weak_interface_that_passes_when_run_falls_back() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `at0` has no inputs, so its axiom is ground and the solver finds a model of the modular
    // query (`(f 1)` is free): it passes when run, so the interface is too weak, which is not
    // a mismatch, and the inlined attempt proves it.
    let mut c = cb("(def f (fn (x) x))
(spec f : (-> Int Int) (prop at0 (eq (f 0) 0)))
(law at1 (eq (f 1) 1))");
    assert_eq!(
        prove_one(&mut c, "f/at0", cfg()).status,
        ProofStatus::Proved
    );
    let check_cfg = CheckConfig {
        time: Duration::from_secs(80),
        prove: Some(cfg()),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("at1".into()), &check_cfg).unwrap();
    let r = rs.iter().find(|r| r.property == "at1").unwrap();
    let p = r.proof.as_ref().unwrap();
    assert_eq!(p.status, ProofStatus::Proved, "{r:?}");
    assert!(p.callees.is_empty(), "{p:?}");
    assert!(r.warnings.is_empty(), "no mismatch: {r:?}");
}
