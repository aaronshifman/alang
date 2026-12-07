//! Modular proofs (V6 A6–A8, A10): a caller is proved against its callees' proved props, used
//! as axioms, and falls back to inlining them (V5) when that fails.

mod common;

use std::time::{Duration, Instant};

use alang_check::prove::{ProveConfig, attempt_one, prove_one};
use alang_check::val::args_json;
use alang_check::{
    CheckConfig, CheckResult, Evidence, ProofStatus, Scope, Seed, Status, Val, absorb, check,
};
use alang_interp::{Config, Halt};
use alang_store::{Codebase, MemberRef, ModularRecord};
use common::{cb, cfg, modular_row};

const SPECS: &str = "(spec append : (forall (a) (-> (List a) (List a) (List a)))
  (prop len-sum (fn (xs ys) (eq (length (append xs ys)) (+ (length xs) (length ys))))))
(def rev (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev r) (Cons x (Nil)))))))
(spec rev : (forall (a) (-> (List a) (List a))) (prop len (fn (xs) (eq (length (rev xs)) (length xs)))))";

/// [`SPECS`] with a second prop of append's, `nil-right`, which rev/len's proof doesn't need.
const SPECS2: &str = "(spec append : (forall (a) (-> (List a) (List a) (List a)))
  (prop len-sum (fn (xs ys) (eq (length (append xs ys)) (+ (length xs) (length ys)))))
  (prop nil-right (fn (xs) (eq (append xs (Nil)) xs))))
(def rev (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev r) (Cons x (Nil)))))))
(spec rev : (forall (a) (-> (List a) (List a))) (prop len (fn (xs) (eq (length (rev xs)) (length xs)))))";

/// Two seconds, for an attempt whose outcome does not matter.
fn short() -> ProveConfig {
    ProveConfig {
        time: Duration::from_secs(2),
        ..cfg()
    }
}

/// [`cfg`] with a minute, and the modular attempt's cap (A7) raised to half of it: rev/len's
/// case `Cons` is about 1.4 s in z3 alone, and more than 4 s on a loaded machine.
fn generous() -> ProveConfig {
    ProveConfig {
        time: Duration::from_secs(60),
        modular_cap: Duration::from_secs(30),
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

/// `twice` under requires `rows`, with a property that `append/len-sum`, as an axiom, proves
/// without induction. Inlined, it would need induction on `xs` with a lemma about `append`
/// (both of its arguments are `xs`), so a proof of it here comes from the modular attempt.
fn twice(rows: &str) -> String {
    format!(
        "{SPECS}
(def twice (fn (xs) (append xs xs)))
(spec twice : (-> (List Int) (List Int))
  {rows}
  (prop len (fn (xs) (eq (length (twice xs)) (+ (length xs) (length xs))))))"
    )
}

const EMPTY: &str = "(requires empty (fn (xs) (match xs ((Nil) true) ((Cons _ _) false))))";
const FULL: &str = "(requires full (fn (xs) (match xs ((Nil) false) ((Cons _ _) true))))";

/// V5.1 R8: a modular proof is checked for a requires that never holds, as an inlined one is.
#[test]
fn a_modular_proof_under_a_requires_that_never_holds_is_vacuous() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // With one row it proves modularly, so the vacuous verdict below is the modular path's.
    let mut c = cb(&twice(FULL));
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(&mut c, "twice/len", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["append"], "{p:?}");
    let mut c = cb(&twice(&format!("{EMPTY}\n  {FULL}")));
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(&mut c, "twice/len", cfg());
    assert_eq!(p.status, ProofStatus::Vacuous, "{p:?}");
    assert_eq!(p.reason.as_deref(), Some("requires never holds"));
}

/// V5.1 R8: a modular proof's satisfiable guard is decided quickly, on the inlined program
/// (the modular one's quantified axioms leave z3 unable to answer `sat`), so the proof has no
/// note and doesn't wait out its budget.
#[test]
fn a_modular_proof_under_a_requires_that_can_hold_is_quick_and_has_no_note() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&twice(FULL));
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    let start = Instant::now();
    let p = attempt_one(&mut c, "twice/len", cfg());
    let took = start.elapsed();
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["append"], "{p:?}");
    assert_eq!(p.reason, None, "{p:?}");
    // A generous margin on a loaded machine: the budget is 20 s, the proof about 50 ms.
    assert!(took < Duration::from_millis(1500), "took {took:?}");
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
    // Sampling with the derived seed is deterministic: it misses 77777 on every run.
    let mut c = cb("(def f (fn (x) (if (eq x 77777) 0 1)))
(spec f : (-> Int Int) (prop one (fn (x) (eq (f x) 1))))
(law uses-f (fn (x) (eq (f x) 1)))");
    // Sampled, never proved: it passes, as sampled evidence, and has no proof row, so it is
    // never an axiom (were it one, it would prove `uses-f` modularly).
    let rs = check(
        &mut c,
        &Scope::Named("f/one".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    let r = rs.iter().find(|r| r.property == "f/one").unwrap();
    assert_eq!(r.status, Status::Passed, "{r:?}");
    assert_eq!(r.evidence, Some(alang_check::Evidence::Sampled), "{r:?}");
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
    let p = prove_one(&mut c, "code-small", generous());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["code"], "{p:?}");
    // False: sampling fails it, and the attempt must not prove it. The refutation may come
    // from either path: a modular model replayed (z3 rarely finds one with a quantified
    // axiom), or the inlined attempt after the modular one gave up. Either way the guarded
    // axiom is consistent; an unguarded one would make the modular query unsat, a "proof"
    // that sampling contradicts.
    let p = prove_one(&mut c, "code-zero", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    assert!(p.callees.is_empty(), "{p:?}");
}

/// A smoke test: the halt cuts the attempt short, cancelled and recorded nowhere. With the
/// slow solver the modular attempt (append's axiom is valid) is the first query, so that is
/// where the halt lands, but the result would look the same had it landed in the inlined one.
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

#[test]
fn a_modular_model_the_inlined_encoding_also_fails_is_a_mismatch() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // V5.1 R9: sabotage (`+` encoded as `-`) is shared by both encodings. f/at0 is proved
    // first without it, so its axiom (f 0) = 0 is valid. Under sabotage the modular query's
    // model has (f 1) /= 1, which passes when run (f is really x), and the pinned inlined query
    // computes (f 1) as (1 - 1) - 1 = -1, so it also calls the law false there: a
    // shared-encoding bug.
    let mut c = cb("(def f (fn (x) (- (+ x 1) 1)))
(spec f : (-> Int Int) (prop at0 (eq (f 0) 0)))
(law at1 (eq (f 1) 1))");
    assert_eq!(
        prove_one(&mut c, "f/at0", cfg()).status,
        ProofStatus::Proved
    );
    let sab = ProveConfig {
        sabotage: true,
        ..cfg()
    };
    let check_cfg = CheckConfig {
        time: Duration::from_secs(80),
        prove: Some(sab),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("at1".into()), &check_cfg).unwrap();
    let r = rs.iter().find(|r| r.property == "at1").unwrap();
    assert!(
        r.warnings
            .iter()
            .any(|w| w.code == "check.smt_mismatch" && w.message.contains("modular attempt")),
        "{r:?}"
    );
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
}

#[test]
fn a_modular_model_over_an_input_is_pinned_with_its_literal() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // V5.1 R9 with an input, so the pinned query prints a real literal (a list). The law is
    // true, so any model of the modular query passes when run; under sabotage the inlined
    // `length` counts down and `f` subtracts 2, so (f (length xs)) /= (length xs) for every xs.
    let mut c = cb("(def f (fn (x) (- (+ x 1) 1)))
(spec f : (-> Int Int) (prop at0 (eq (f 0) 0)))
(law at1 (fn (xs) (eq (f (length xs)) (length xs))))");
    assert_eq!(
        prove_one(&mut c, "f/at0", cfg()).status,
        ProofStatus::Proved
    );
    let sab = ProveConfig {
        sabotage: true,
        ..cfg()
    };
    let check_cfg = CheckConfig {
        time: Duration::from_secs(80),
        prove: Some(sab),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("at1".into()), &check_cfg).unwrap();
    let r = rs.iter().find(|r| r.property == "at1").unwrap();
    let w = r
        .warnings
        .iter()
        .find(|w| w.code == "check.smt_mismatch" && w.message.contains("modular attempt"))
        .unwrap_or_else(|| panic!("{r:?}"));
    assert!(w.message.contains("(xs = "), "{w:?}");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
}

#[test]
fn an_inlined_proof_after_a_modular_mismatch_is_not_kept() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // The too-weak scenario, with the pinned query forced to `sat`: the inlined attempt proves
    // the law, but the (forced) mismatch contradicts it, so it is neither shown nor stored.
    let mut c = cb("(def f (fn (x) x))
(spec f : (-> Int Int) (prop at0 (eq (f 0) 0)))
(law at1 (eq (f 1) 1))");
    assert_eq!(
        prove_one(&mut c, "f/at0", cfg()).status,
        ProofStatus::Proved
    );
    let plain = CheckConfig {
        time: Duration::from_secs(60),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("at1".into()), &plain).unwrap();
    assert_eq!(rs[0].status, Status::Passed, "{rs:?}");
    let before = c.cache_rows().unwrap();
    let forced = ProveConfig {
        force_pinned_sat: true,
        ..cfg()
    };
    let check_cfg = CheckConfig {
        time: Duration::from_secs(80),
        prove: Some(forced),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("at1".into()), &check_cfg).unwrap();
    let r = rs.iter().find(|r| r.property == "at1").unwrap();
    assert!(
        r.warnings
            .iter()
            .any(|w| w.code == "check.smt_mismatch" && w.message.contains("modular attempt")),
        "{r:?}"
    );
    let p = r.proof.as_ref().unwrap();
    assert_eq!(p.status, ProofStatus::Unknown, "{r:?}");
    assert_eq!(
        p.reason.as_deref(),
        Some("the modular attempt found an encoding mismatch"),
        "{r:?}"
    );
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(c.cache_rows().unwrap(), before);
}

#[test]
fn a_modular_proof_that_a_concrete_input_contradicts_names_its_callees() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `f/one` is false, but a (forged) proof row says it was proved against `f`: its axiom
    // proves `uses-f`, which sampling fails. The mismatch blames the callee's proof.
    let mut c = cb("(def f (fn (x) 0))
(spec f : (-> Int Int) (prop one (fn (x) (eq (f x) 1))))
(law uses-f (fn (x) (eq (f x) 1)))");
    let f = c.current_member(alang_store::Kind::Term, "f").unwrap();
    c.record_proof(&alang_store::ProofRecord {
        prop: member(&c, "f/one"),
        implementation: f,
        method: "smt".into(),
        solver: "z3 5.4.1".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    })
    .unwrap();
    let check_cfg = CheckConfig {
        time: Duration::from_secs(80),
        prove: Some(cfg()),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("uses-f".into()), &check_cfg).unwrap();
    let r = rs.iter().find(|r| r.property == "uses-f").unwrap();
    assert_eq!(r.status, Status::Failed, "{r:?}");
    let p = r.proof.as_ref().unwrap();
    assert_eq!(p.status, ProofStatus::Unknown, "{r:?}");
    let w = &r.warnings[0];
    assert_eq!(w.code, "check.smt_mismatch", "{r:?}");
    assert!(
        w.message
            .contains("one of the proofs it rests on (props of f) or the SMT encoding is wrong"),
        "{}",
        w.message
    );
}

#[test]
fn another_solvers_proof_is_proved_again_inline_and_stored_again() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    // `uses` would be proved modularly through `dbl/twice`; a re-proof of another solver's
    // V5 proof (A15) is V5's, so it is stored again under the running solver's label.
    let mut c = cb("(def dbl (fn (n) (+ n n)))
(spec dbl : (-> Int Int) (prop twice (fn (n) (eq (dbl n) (* 2 n)))))
(law uses (fn (n) (eq (dbl n) (* 2 n))))");
    assert_eq!(
        prove_one(&mut c, "dbl/twice", cfg()).status,
        ProofStatus::Proved
    );
    let uses = member(&c, "uses");
    c.record_proof(&alang_store::ProofRecord {
        prop: uses,
        implementation: None,
        method: "smt".into(),
        solver: "other 0.0.1".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    })
    .unwrap();
    let p = prove_one(&mut c, "uses", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert!(p.callees.is_empty(), "{p:?}");
    let label = alang_smt::Solver::start(&spec).unwrap().label().to_string();
    let row = c.proof_record(uses, None).unwrap().unwrap();
    assert_eq!(row.solver, label);
    // Without a stored proof to re-prove, it is modular.
    c.forget_proof(uses, None).unwrap();
    let p = prove_one(&mut c, "uses", generous());
    assert_eq!(p.callees, ["dbl"], "{p:?}");
}

#[test]
fn a_timed_out_fallback_says_what_the_modular_attempt_took_which_is_capped() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(SPECS);
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    // The slow solver never answers: the modular attempt runs out its share, capped at 4 s
    // (half of the 16 s budget would be 8 s), then the inlined one runs out the rest.
    let slow = ProveConfig {
        time: Duration::from_secs(16),
        solver: Some(alang_smt::test_slow_solver()),
        ..ProveConfig::default()
    };
    let p = prove_one(&mut c, "rev/len", slow);
    assert_eq!(p.status, ProofStatus::Timeout, "{p:?}");
    let why = p.reason.as_deref().unwrap();
    let ms: u64 = why
        .rsplit_once(", after ")
        .and_then(|(_, t)| t.strip_suffix(" ms on the modular attempt"))
        .and_then(|t| t.parse().ok())
        .unwrap_or_else(|| panic!("{why}"));
    // At least its share less the 50 ms margin (A17), and well short of half the budget.
    assert!((3900..7000).contains(&ms), "{why}");
}

// Task 4: modular evidence, cached by its query (A9).

/// `n`'s result from a plain `check` (no `prove`): what the cache says, with no solver.
fn plain(c: &mut Codebase, n: &str) -> CheckResult {
    check(c, &Scope::Named(n.into()), &CheckConfig::default())
        .unwrap()
        .into_iter()
        .find(|r| r.property == n)
        .unwrap()
}

/// The only cached modular proof row.
fn the_modular_row(c: &Codebase) -> ModularRecord {
    let mut rows = c.cache_rows().unwrap().modular_proofs;
    assert_eq!(rows.len(), 1, "{rows:#?}");
    rows.remove(0)
}

/// `n`'s plain check shows its modular row, not a fresh proof: the row is relabelled first,
/// and the result carries that label. (A plain check never makes a prover; the process-wide
/// prover count would race with the other tests in this binary.)
fn assert_cached(c: &mut Codebase, n: &str) {
    let row = the_modular_row(c);
    let marked = ModularRecord {
        solver: "cached 0".into(),
        ..row.clone()
    };
    c.record_modular_proof(&marked).unwrap();
    let r = plain(c, n);
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof.unwrap().solver.as_deref(), Some("cached 0"));
    assert_eq!(the_modular_row(c), marked, "a plain check writes no proof");
    c.record_modular_proof(&row).unwrap();
}

/// rev/len proved modularly through append/len-sum, after append/len-sum is proved.
fn rev_proved_modularly(c: &mut Codebase) {
    assert_eq!(
        prove_one(c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(c, "rev/len", generous());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["append"], "{p:?}");
}

#[test]
fn a_modular_proof_is_stored_by_its_query() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(SPECS);
    rev_proved_modularly(&mut c);
    let row = the_modular_row(&c);
    assert_eq!(
        (
            row.prop_name.as_str(),
            row.method.as_str(),
            row.callees.as_str()
        ),
        ("rev/len", "induction on xs", "[\"append\"]"),
        "{row:?}"
    );
    assert_eq!(row.encoding, alang_smt::ENCODING_VERSION);
    // Not a V5 row: those are keyed by the implementations, which this proof does not rest on.
    let rev = c.current_member(alang_store::Kind::Term, "rev").unwrap();
    assert_eq!(c.proof_record(member(&c, "rev/len"), rev).unwrap(), None);
    // A plain check shows it from the row (relabelled here so that the label says so).
    let r = plain(&mut c, "rev/len");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof.unwrap().callees, ["append"]);
    assert_cached(&mut c, "rev/len");
    // So do `cached` and `cached_all`.
    let r = &alang_check::cached(&c, "rev/len").unwrap()[0];
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    let all = alang_check::cached_all(&c).unwrap();
    let r = all.iter().find(|r| r.property == "rev/len").unwrap();
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
}

#[test]
fn a_modular_proof_survives_a_reproved_callee_change() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(SPECS);
    rev_proved_modularly(&mut c);
    // A different, equivalent append: its own proof is gone, so rev/len drops to sampled.
    c.update(
        "append",
        "(def append (fn (xs ys) (match xs ((Cons x r) (Cons x (append r ys))) ((Nil) ys))))",
    )
    .unwrap();
    let r = plain(&mut c, "rev/len");
    assert_eq!(r.status, Status::Passed, "{r:?}");
    assert_eq!(r.evidence, Some(Evidence::Sampled), "{r:?}");
    // Re-prove append only: rev/len is proved again without a solver call for it.
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    let r = plain(&mut c, "rev/len");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof.unwrap().callees, ["append"]);
    assert_cached(&mut c, "rev/len");
    // Still the one row, from before the change.
    the_modular_row(&c);
}

#[test]
fn a_caller_drops_to_weaker_evidence_when_the_callees_props_fail() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(SPECS);
    rev_proved_modularly(&mut c);
    // A wrong append (drops ys): len-sum fails, so it is never re-proved.
    c.update("append", "(def append (fn (xs ys) xs))").unwrap();
    let p = prove_one(&mut c, "append/len-sum", cfg());
    assert_ne!(p.status, ProofStatus::Proved, "{p:?}");
    let r = plain(&mut c, "rev/len");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof, None, "{r:?}");
}

#[test]
fn a_fallback_proof_depends_on_implementations() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // two/shape needs append's body (len-sum is too weak for it): its proof is V5's, keyed by
    // the implementations, so unlike a modular proof it does not survive a change to append.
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
    assert!(p.callees.is_empty(), "{p:?}");
    assert!(c.cache_rows().unwrap().modular_proofs.is_empty());
    let two = c.current_member(alang_store::Kind::Term, "two").unwrap();
    assert!(
        c.proof_record(member(&c, "two/shape"), two)
            .unwrap()
            .is_some()
    );
    assert_eq!(plain(&mut c, "two/shape").evidence, Some(Evidence::Proved));
    c.update(
        "append",
        "(def append (fn (xs ys) (match xs ((Cons x r) (Cons x (append r ys))) ((Nil) ys))))",
    )
    .unwrap();
    // Re-proving append does not bring it back: it rests on append's old body.
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    let r = plain(&mut c, "two/shape");
    assert_eq!(r.status, Status::Passed, "{r:?}");
    assert_eq!(r.evidence, Some(Evidence::Sampled), "{r:?}");
    // Proving it again does.
    let p = prove_one(&mut c, "two/shape", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(plain(&mut c, "two/shape").evidence, Some(Evidence::Proved));
}

#[test]
fn proving_with_cached_modular_rows_merges_from_a_snapshot() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(SPECS);
    assert_eq!(
        prove_one(&mut c, "append/len-sum", cfg()).status,
        ProofStatus::Proved
    );
    // Proved on a snapshot, as the MCP server checks off its worker (C5b).
    let mut snap = c.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    let p = prove_one(&mut snap, "rev/len", generous());
    assert_eq!(p.callees, ["append"], "{p:?}");
    let delta = snap.cache_rows().unwrap().since(&before);
    assert_eq!(delta.modular_proofs.len(), 1, "{delta:#?}");
    assert!(delta.modular_proofs[0].before.is_none());
    assert!(c.cache_rows().unwrap().modular_proofs.is_empty());
    let notes = absorb(&mut c, &delta).unwrap();
    assert!(notes.is_empty(), "{notes:?}");
    assert_eq!(the_modular_row(&c), delta.modular_proofs[0].after);
    let r = plain(&mut c, "rev/len");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof.unwrap().callees, ["append"]);
    // Forgotten on another snapshot (the row's callee proof is gone there, and a re-proof by
    // another solver failed), the forget merges too.
    let mut snap = c.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    snap.forget_modular_proof(delta.modular_proofs[0].after.key)
        .unwrap();
    let gone = snap.cache_rows().unwrap().since(&before);
    assert_eq!(gone.forgotten_modular.len(), 1, "{gone:#?}");
    absorb(&mut c, &gone).unwrap();
    assert!(c.cache_rows().unwrap().modular_proofs.is_empty());
}

#[test]
fn a_contradicted_modular_proof_is_forgotten() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // Sampling with the derived seed is deterministic, and misses 77777 on every run; the
    // fixed-seed rerun below finds it because a remembered counterexample is tried first.
    // `f/one` is false only at 77777, which sampling misses; a (forged) proof row says it was
    // proved against `f`, so its axiom proves `uses-f` modularly, and that proof is stored.
    let mut c = cb("(def f (fn (x) (if (eq x 77777) 0 1)))
(spec f : (-> Int Int) (prop one (fn (x) (eq (f x) 1))))
(law uses-f (fn (x) (eq (f x) 1)))");
    let f = c.current_member(alang_store::Kind::Term, "f").unwrap();
    c.record_proof(&alang_store::ProofRecord {
        prop: member(&c, "f/one"),
        implementation: f,
        method: "smt".into(),
        solver: "z3 0".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    })
    .unwrap();
    let p = prove_one(&mut c, "uses-f", generous());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["f"], "{p:?}");
    let row = the_modular_row(&c);
    // Then a failing input is remembered, and a fresh sampling run (a fixed seed) finds it.
    let uses = member(&c, "uses-f");
    c.remember_counterexample(uses, &args_json(&[Val::Int(77777)]))
        .unwrap();
    let rerun = CheckConfig {
        seed: Seed::Fixed(1),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::Named("uses-f".into()), &rerun).unwrap();
    let r = rs.iter().find(|r| r.property == "uses-f").unwrap();
    assert_eq!(r.status, Status::Failed, "{r:?}");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    let w = r
        .warnings
        .iter()
        .find(|w| w.code == "check.smt_mismatch")
        .unwrap_or_else(|| panic!("{r:?}"));
    assert!(
        w.message.starts_with("a cached proof (")
            && w.message
                .contains("says it holds, but it is false when run at (x = 77777)")
            && w.message
                .contains("one of the proofs it rests on (props of f)"),
        "{w:?}"
    );
    assert_eq!(r.proof.as_ref().unwrap().status, ProofStatus::Unknown);
    // The row is gone, by its key; the callee's (forged) row is not this proof's to forget.
    assert_eq!(c.modular_proof(row.key).unwrap(), None);
    assert!(c.proof_record(member(&c, "f/one"), f).unwrap().is_some());
    let r = plain(&mut c, "uses-f");
    assert!(r.warnings.is_empty(), "{r:?}");
    assert_eq!(r.proof, None);
}

#[test]
fn another_solvers_modular_proof_is_proved_again_and_relabelled() {
    let Some(spec) = alang_smt::test_solver() else {
        return;
    };
    let mut c = cb(SPECS);
    rev_proved_modularly(&mut c);
    let row = the_modular_row(&c);
    let other = ModularRecord {
        solver: "other 0.0.1".into(),
        ..row.clone()
    };
    c.record_modular_proof(&other).unwrap();
    // Without proving, it counts.
    assert_eq!(plain(&mut c, "rev/len").evidence, Some(Evidence::Proved));
    // With proving, it is proved again, modularly, and stored again under the running label,
    // at the same key: it is not proved again by the next check.
    let p = prove_one(&mut c, "rev/len", generous());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["append"], "{p:?}");
    let label = alang_smt::Solver::start(&spec).unwrap().label().to_string();
    assert_eq!(
        the_modular_row(&c),
        ModularRecord {
            solver: label.clone(),
            ..row
        }
    );
    let p = prove_one(&mut c, "rev/len", generous());
    assert_eq!(p.solver.as_deref(), Some(label.as_str()), "{p:?}");
    assert_eq!(p.callees, ["append"], "{p:?}");
}

#[test]
fn a_proof_stored_during_a_call_is_seen_by_the_rest_of_it() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // A stray modular row of rev/len makes planning decide rev/len's modular validity, and so
    // whether append/len-sum is valid, before append/len-sum is proved in the same call. Once it
    // is, rev/len's attempt must see it: the call's memo is dropped on every store.
    let mut c = cb(SPECS);
    c.record_modular_proof(&modular_row(0, "rev/len")).unwrap();
    let all = CheckConfig {
        time: Duration::from_secs(180),
        prove: Some(generous()),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::All, &all).unwrap();
    let names: Vec<&str> = rs.iter().map(|r| r.property.as_str()).collect();
    assert_eq!(names, ["append/len-sum", "rev/len"], "{rs:#?}");
    for r in &rs {
        let p = r.proof.as_ref().unwrap();
        assert_eq!(p.status, ProofStatus::Proved, "{r:?}");
    }
    assert_eq!(rs[1].proof.as_ref().unwrap().callees, ["append"], "{rs:#?}");
}

#[test]
fn a_proof_forgotten_during_a_call_invalidates_the_rest_of_its_modular_proofs() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `uses-f` is true, and proved modularly through f/one, whose (forged) proof row is wrong:
    // f/one is false at 77777, which derived-seed sampling (deterministic) misses; the
    // fixed-seed rerun finds it because a remembered counterexample is tried first.
    // A plain check that finds that forgets f/one's row; `uses-f`,
    // planned before then, must not be shown proved through the axiom that row gave.
    let mut c = cb("(def f (fn (x) (if (eq x 77777) 0 1)))
(spec f : (-> Int Int) (prop one (fn (x) (eq (f x) 1))))
(law uses-f (fn (x) (>= (f x) 0)))");
    let f = c.current_member(alang_store::Kind::Term, "f").unwrap();
    let one = member(&c, "f/one");
    c.record_proof(&alang_store::ProofRecord {
        prop: one,
        implementation: f,
        method: "smt".into(),
        solver: "z3 0".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    })
    .unwrap();
    let p = prove_one(&mut c, "uses-f", generous());
    assert_eq!(p.callees, ["f"], "{p:?}");
    let row = the_modular_row(&c);
    c.remember_counterexample(one, &args_json(&[Val::Int(77777)]))
        .unwrap();
    let rerun = CheckConfig {
        seed: Seed::Fixed(1),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::All, &rerun).unwrap();
    let names: Vec<&str> = rs.iter().map(|r| r.property.as_str()).collect();
    assert_eq!(names, ["f/one", "uses-f"], "{rs:#?}");
    assert_eq!(rs[0].status, Status::Failed, "{rs:#?}");
    assert!(c.proof_record(one, f).unwrap().is_none());
    assert_eq!(rs[1].status, Status::Passed, "{rs:#?}");
    assert_eq!(rs[1].evidence, Some(Evidence::Sampled), "{rs:#?}");
    assert_eq!(rs[1].proof, None, "{rs:#?}");
    // Not valid now, but not contradicted: the row stays, for when f/one is proved again.
    assert_eq!(c.modular_proof(row.key).unwrap(), Some(row));
}

#[test]
fn a_refuted_callee_prop_is_no_axiom_even_before_its_proof_is_forgotten() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // As above: f/one is false only at 77777, which derived-seed sampling (deterministic)
    // misses, and a forged proof row makes it an axiom that proves `uses-f` modularly.
    let mut c = cb("(def f (fn (x) (if (eq x 77777) 0 1)))
(spec f : (-> Int Int) (prop one (fn (x) (eq (f x) 1))))
(law uses-f (fn (x) (>= (f x) 0)))");
    let f = c.current_member(alang_store::Kind::Term, "f").unwrap();
    let one = member(&c, "f/one");
    c.record_proof(&alang_store::ProofRecord {
        prop: one,
        implementation: f,
        method: "smt".into(),
        solver: "z3 0".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    })
    .unwrap();
    let p = prove_one(&mut c, "uses-f", generous());
    assert_eq!(p.callees, ["f"], "{p:?}");
    // A refutation of f/one is merged (say), but its proof row is not forgotten yet: f/one is
    // no axiom, so `uses-f` is not shown proved through it, by `cached` or a plain check.
    c.record_check(&alang_store::CheckRecord {
        prop: one,
        implementation: f,
        status: "failed".into(),
        trials: 1,
        seed: 0,
        counterexample: Some("[\"77777\"]".into()),
        fault: None,
        discarded: None,
        evidence: "sampled".into(),
        bound: None,
        complete: false,
        generator: alang_check::GENERATOR_VERSION,
    })
    .unwrap();
    assert!(c.proof_record(one, f).unwrap().is_some());
    let r = &alang_check::cached(&c, "uses-f").unwrap()[0];
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    let r = plain(&mut c, "uses-f");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof, None, "{r:?}");
}

#[test]
fn a_modular_proof_stays_valid_after_a_callee_prop_is_proved_in_the_same_call() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // rev/len's row rests on len-sum alone. In one call, append/nil-right is proved first,
    // which adds an axiom: rev/len's query, built now, changes, but its row's axioms are all
    // still proved (V5.1 item 4), so the row stays valid and rev/len is not proved again.
    let mut c = cb(SPECS2);
    rev_proved_modularly(&mut c);
    let old = the_modular_row(&c);
    let all = CheckConfig {
        time: Duration::from_secs(180),
        prove: Some(generous()),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::All, &all).unwrap();
    let names: Vec<&str> = rs.iter().map(|r| r.property.as_str()).collect();
    assert_eq!(
        names,
        ["append/len-sum", "append/nil-right", "rev/len"],
        "{rs:#?}"
    );
    for r in &rs {
        assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    }
    assert_eq!(rs[2].proof.as_ref().unwrap().callees, ["append"], "{rs:#?}");
    assert_eq!(the_modular_row(&c), old, "no new row");
    // The old row is the valid one: shown by a plain check.
    let r = plain(&mut c, "rev/len");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
}

#[test]
fn a_callee_whose_props_never_reach_it_is_inlined() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // c/trivial is proved, but never calls c, so its proof never covered c's body, which
    // divides by zero at 77777 (derived-seed sampling, deterministic, misses it). Were c
    // abstracted through it, `uses` would be "proved, modular via c" though (c 77777) faults.
    let mut c = cb("(def c (fn (x) (/ 1 (- x 77777))))
(spec c : (-> Int Int) (prop trivial (fn (x) (eq x x))))
(law uses (fn (x) (eq (c x) (c x))))");
    assert_eq!(
        prove_one(&mut c, "c/trivial", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(&mut c, "uses", generous());
    assert!(p.callees.is_empty(), "{p:?}");
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert!(
        p.reason
            .as_deref()
            .is_some_and(|r| r.starts_with("possible division by zero")),
        "{p:?}"
    );
    assert!(c.cache_rows().unwrap().modular_proofs.is_empty());
}

#[test]
fn a_prop_that_reaches_its_callee_carries_props_that_do_not() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `pos` calls f, so its proof covered f's body: f is abstracted, and `other` (true, proved,
    // but not about f) comes along as an axiom too.
    let mut c = cb("(def f (fn (x) (if (> x 0) x 1)))
(spec f : (-> Int Int) (prop pos (fn (x) (> (f x) 0))) (prop other (fn (x) (eq (+ x 0) x))))
(law uses (fn (x) (>= (f x) 1)))");
    for n in ["f/pos", "f/other"] {
        assert_eq!(
            prove_one(&mut c, n, cfg()).status,
            ProofStatus::Proved,
            "{n}"
        );
    }
    let p = prove_one(&mut c, "uses", generous());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["f"], "{p:?}");
}

#[test]
fn under_prove_callees_are_proved_before_their_callers() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `a-quad` sorts before `z-dbl`, which it calls: one `check --prove` over everything
    // proves z-dbl's prop first, so a-quad/four is proved modularly through it (attempted
    // first, it would be proved inline, with no callees), and that proof is the one a later
    // plain check finds. Results still come in name order.
    let mut c = cb("(def z-dbl (fn (n) (+ n n)))
(spec z-dbl : (-> Int Int) (prop twice (fn (n) (eq (z-dbl n) (* 2 n)))))
(def a-quad (fn (n) (z-dbl (z-dbl n))))
(spec a-quad : (-> Int Int) (prop four (fn (n) (eq (a-quad n) (* 4 n)))))");
    let all = CheckConfig {
        time: Duration::from_secs(180),
        prove: Some(generous()),
        ..CheckConfig::default()
    };
    let rs = check(&mut c, &Scope::All, &all).unwrap();
    let names: Vec<&str> = rs.iter().map(|r| r.property.as_str()).collect();
    assert_eq!(names, ["a-quad/four", "z-dbl/twice"], "{rs:#?}");
    assert_eq!(rs[0].proof.as_ref().unwrap().callees, ["z-dbl"], "{rs:#?}");
    let r = plain(&mut c, "a-quad/four");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof.unwrap().callees, ["z-dbl"]);
}

/// Letrec on the modular path (LR1): `f`'s interface prop reaches `f` through a local
/// function, so its proof covers `f`'s body (itself with a letrec), and it is an axiom for a
/// law about `f`, and for one whose own local function calls `f`.
#[test]
fn a_letrec_in_an_interface_prop_is_an_axiom() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(def f (fn (x) (letrec ((g (fn (y) (if (> y 0) y 1)))) (g x))))
(spec f : (-> Int Int) (prop pos (fn (x) (letrec ((h (fn (y) (> (f y) 0)))) (h x)))))
(def user (fn (x) (letrec ((k (fn (y) (f y)))) (k x))))
(law uses (fn (x) (>= (f x) 1)))
(law uses-local (fn (x) (>= (user x) 1)))",
    );
    assert_eq!(
        prove_one(&mut c, "f/pos", cfg()).status,
        ProofStatus::Proved
    );
    for n in ["uses", "uses-local"] {
        let p = prove_one(&mut c, n, generous());
        assert_eq!(p.status, ProofStatus::Proved, "{n}: {p:?}");
        assert_eq!(p.callees, ["f"], "{n}: {p:?}");
    }
}

#[test]
fn a_call_of_an_abstracted_callee_must_meet_its_requires() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // V5.1 item 3: per/bounded's proof covers per's division only under `nonzero`, so l's
    // call (per 0) must not be proved through it: (l 1234567) divides by zero.
    let mut c = cb("(def per (fn (n) (/ 100 n)))
(spec per : (-> Int Int)
  (requires nonzero (fn (n) (not (eq n 0))))
  (prop bounded (fn (n) (<= (per n) 100))))
(law l (fn (n) (if (eq n 1234567) (eq (per 0) (per 0)) true)))");
    assert_eq!(
        prove_one(&mut c, "per/bounded", cfg()).status,
        ProofStatus::Proved
    );
    let p = prove_one(&mut c, "l", cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    let why = p.reason.unwrap();
    assert!(
        why.starts_with("a call may break per/nonzero at l/"),
        "{why}"
    );
}

#[test]
fn a_proof_that_assumed_requires_rows_holds_only_while_they_are_current() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // V5.1 item 3: per/p's proof assumes `nonzero` in per's division. Replacing the row
    // leaves p's hash as it was, so the cached proof must check the row itself: else l
    // proves through it, yet (l 1234567) divides by zero.
    const P: &str = "(prop p (fn (n) (<= (per (if (eq n 0) 1 n)) 100)))";
    let mut c = cb(&format!(
        "(def per (fn (n) (/ 100 n)))
(spec per : (-> Int Int)
  (requires nonzero (fn (n) (not (eq n 0))))
  {P})
(law l (fn (n) (if (eq n 1234567) (eq (per 0) (per 0)) true)))"
    ));
    let p = prove_one(&mut c, "per/p", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert!(p.assumptions.is_empty(), "rows are no assumptions: {p:?}");
    let shown = |c: &Codebase| {
        let r = alang_check::cached(c, "per/p").unwrap();
        r[0].proof
            .as_ref()
            .map(|p| (p.status, p.assumptions.clone()))
    };
    assert_eq!(shown(&c), Some((ProofStatus::Proved, Vec::new())));
    let before = member(&c, "per/p");
    c.update(
        "per",
        &format!("(spec per : (-> Int Int) (requires any (fn (n) true)) {P})"),
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(member(&c, "per/p"), before, "the prop's hash is unchanged");
    assert_eq!(shown(&c), None, "the proof rested on `nonzero`");
    let l = prove_one(&mut c, "l", cfg());
    assert_ne!(l.status, ProofStatus::Proved, "{l:?}");
}

#[test]
fn a_row_outside_the_fragment_leaves_an_abstracted_callees_other_rows_checked() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // V5.1 item 3: adding `short`, outside the fragment, keeps per/p's proof (it rests on
    // `nonzero`, still current), so l's calls of the abstracted per must still meet
    // `nonzero`: (l 1234567) divides by zero.
    const P: &str = "(prop p (fn (n) (<= (per (if (eq n 0) 1 n)) 100)))";
    let mut c = cb(&format!(
        "(def per (fn (n) (/ 100 n)))
(spec per : (-> Int Int)
  (requires nonzero (fn (n) (not (eq n 0))))
  {P})
(law l (fn (n) (if (eq n 1234567) (eq (per 0) (per 0)) true)))"
    ));
    let p = prove_one(&mut c, "per/p", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    c.update(
        "per",
        &format!(
            "(spec per : (-> Int Int)
  (requires nonzero (fn (n) (not (eq n 0))))
  (requires short (fn (n) (eq (string-length \"ab\") 2)))
  {P})"
        ),
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let r = alang_check::cached(&c, "per/p").unwrap();
    let still = r[0].proof.as_ref().map(|p| p.status);
    assert_eq!(
        still,
        Some(ProofStatus::Proved),
        "per/p's proof stays valid"
    );
    let l = prove_one(&mut c, "l", cfg());
    assert_ne!(l.status, ProofStatus::Proved, "{l:?}");
    // The modular attempt fails its call obligation; the inlined one, with `per`'s rows not
    // all in the fragment, assumes none, so per's division is unguarded.
    let why = l.reason.unwrap_or_default();
    assert!(
        why.starts_with("possible division by zero at per/"),
        "{why}"
    );
}

// V5.1 item 4: the monotone modular key.

#[test]
fn proving_one_more_callee_prop_keeps_the_callers_modular_proof() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // std's drop/with-take had this shape: a callee prop proved after its caller.
    let mut c = cb(SPECS2);
    rev_proved_modularly(&mut c);
    let row = the_modular_row(&c);
    // A new axiom for append: rev/len's query, built now, has one more axiom.
    assert_eq!(
        prove_one(&mut c, "append/nil-right", cfg()).status,
        ProofStatus::Proved
    );
    let r = plain(&mut c, "rev/len");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof.unwrap().callees, ["append"]);
    // From the very row proved before, which the plain check shows.
    assert_eq!(the_modular_row(&c), row);
    assert_cached(&mut c, "rev/len");
}

#[test]
fn a_modular_proof_is_not_kept_when_an_axiom_it_used_is_no_longer_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // rev/len is proved with both of append's props as axioms.
    let mut c = cb(SPECS2);
    assert_eq!(
        prove_one(&mut c, "append/nil-right", cfg()).status,
        ProofStatus::Proved
    );
    rev_proved_modularly(&mut c);
    the_modular_row(&c);
    assert_eq!(
        plain(&mut c, "rev/len").evidence,
        Some(Evidence::Proved),
        "rev/len's row is valid while both are proved"
    );
    // nil-right's proof forgotten: len-sum alone is still proved, but the row used nil-right.
    let append = c.current_member(alang_store::Kind::Term, "append").unwrap();
    c.forget_proof(member(&c, "append/nil-right"), append)
        .unwrap();
    let r = plain(&mut c, "rev/len");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof, None, "{r:?}");
    let r = &alang_check::cached(&c, "rev/len").unwrap()[0];
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
}

#[test]
fn a_kept_modular_proof_still_needs_the_requires_rows_it_assumed() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // l's modular proof abstracts g (through g/up) and inlines per, whose division it proves
    // assuming `nonzero` (V5.1 item 3). Proving g/more changes l's query, built now, but the
    // row stays valid through its axioms (item 4); its assumed row must still be checked.
    let mut c = cb("(def per (fn (n) (/ 100 n)))
(spec per : (-> Int Int) (requires nonzero (fn (n) (not (eq n 0)))))
(def g (fn (x) (max x 101)))
(spec g : (-> Int Int)
  (prop up (fn (x) (>= (g x) 101)))
  (prop more (fn (x) (>= (g x) x))))
(law l (fn (n) (if (> n 0) (<= (per n) (g 100)) true)))");
    assert_eq!(prove_one(&mut c, "g/up", cfg()).status, ProofStatus::Proved);
    let p = prove_one(&mut c, "l", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["g"], "{p:?}");
    let row = the_modular_row(&c);
    assert!(row.assumptions.contains("per/nonzero"), "{row:?}");
    assert_eq!(
        prove_one(&mut c, "g/more", cfg()).status,
        ProofStatus::Proved
    );
    let r = plain(&mut c, "l");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(the_modular_row(&c), row);
    // `nonzero` replaced: the row assumed it, so it is no longer valid.
    c.update(
        "per",
        "(spec per : (-> Int Int) (requires any (fn (n) true)))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let r = plain(&mut c, "l");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof, None, "{r:?}");
}

#[test]
fn a_kept_modular_proof_still_needs_the_assumptions_it_rests_on() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // l's modular proof abstracts g (through g/up) and rests on gcd's assume-total. Proving
    // g/more keeps the row (V5.1 item 4) only while that assumption is still made.
    let mut c = cb("(def gcd (fn (a b) (if (eq b 0) (abs a) (gcd b (% a b)))))
(assume-total gcd)
(def g (fn (x) (max x 101)))
(spec g : (-> Int Int)
  (prop up (fn (x) (>= (g x) 101)))
  (prop more (fn (x) (>= (g x) x))))
(law l (fn (a) (>= (g (gcd a 1)) 101)))");
    assert_eq!(prove_one(&mut c, "g/up", cfg()).status, ProofStatus::Proved);
    let p = prove_one(&mut c, "l", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(
        (p.callees, p.assumptions),
        (vec!["g".to_string()], vec!["gcd".to_string()])
    );
    let row = the_modular_row(&c);
    assert_eq!(
        prove_one(&mut c, "g/more", cfg()).status,
        ProofStatus::Proved
    );
    // Valid through its axioms (V5.1 item 4) while gcd is assumed total.
    let r = plain(&mut c, "l");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(the_modular_row(&c), row);
    c.unassume("gcd").unwrap();
    let r = plain(&mut c, "l");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof, None, "{r:?}");
    // The same claim made again revalidates it.
    c.define("(assume-total gcd)").unwrap();
    let r = plain(&mut c, "l");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
}

#[test]
fn a_kept_modular_proof_survives_a_reimplemented_callee_once_its_props_are_proved_again() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // rev/len's row used len-sum, recorded against the append of the time. After nil-right
    // is proved (the row kept by its axioms) and append is reimplemented, proving both of
    // append's props again brings the row back: its axioms are matched by prop.
    let mut c = cb(SPECS2);
    rev_proved_modularly(&mut c);
    let row = the_modular_row(&c);
    assert_eq!(
        prove_one(&mut c, "append/nil-right", cfg()).status,
        ProofStatus::Proved
    );
    assert_eq!(plain(&mut c, "rev/len").evidence, Some(Evidence::Proved));
    c.update(
        "append",
        "(def append (fn (xs ys) (match xs ((Cons x r) (Cons x (append r ys))) ((Nil) ys))))",
    )
    .unwrap();
    assert_eq!(plain(&mut c, "rev/len").evidence, Some(Evidence::Sampled));
    for p in ["append/len-sum", "append/nil-right"] {
        assert_eq!(
            prove_one(&mut c, p, cfg()).status,
            ProofStatus::Proved,
            "{p}"
        );
    }
    let r = plain(&mut c, "rev/len");
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof.unwrap().callees, ["append"]);
    assert_eq!(the_modular_row(&c), row);
}

#[test]
fn a_kept_modular_row_whose_assumptions_are_withdrawn_is_not_valid() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // rev/len's row is kept by its axioms (V5.1 item 4) once nil-right is proved. The row,
    // rewritten to rest on an assumption nobody makes, has the very key the restricted
    // program gives, so only its assumptions can reject it.
    let mut c = cb(SPECS2);
    rev_proved_modularly(&mut c);
    assert_eq!(
        prove_one(&mut c, "append/nil-right", cfg()).status,
        ProofStatus::Proved
    );
    assert_eq!(plain(&mut c, "rev/len").evidence, Some(Evidence::Proved));
    let row = the_modular_row(&c);
    let unmade = ModularRecord {
        assumptions: format!(r#"[["nosuch","{}",0]]"#, alang_store::Hash([7; 32])),
        ..row.clone()
    };
    c.record_modular_proof(&unmade).unwrap();
    let r = plain(&mut c, "rev/len");
    assert_ne!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.proof, None, "{r:?}");
    c.record_modular_proof(&row).unwrap();
    assert_eq!(plain(&mut c, "rev/len").evidence, Some(Evidence::Proved));
}

/// Two callees whose specs write the same prop text share one prop member (its subject is a
/// lambda parameter). Each callee's axiom lifts its own lambdas: were c2's axiom to reuse the
/// lambda lifted for c1's, it would mix the two callees into a formula nobody proved, and
/// `bad` (false at 123456789) would follow.
#[test]
fn two_callees_sharing_a_prop_member_lift_their_own_lambdas() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def app (fn (f x) (f x)))
(def c1 (fn (x) (+ x 1)))
(def c2 (fn (x) (+ x 2)))
(spec c1 : (-> Int Int) (prop p (fn (x) (eq (app (fn (y) (c1 y)) x) (c1 x)))))
(spec c2 : (-> Int Int) (prop p (fn (x) (eq (app (fn (y) (c2 y)) x) (c2 x)))))
(law bad (fn (x) (if (eq x 123456789) (eq (c1 x) (c2 x)) true)))");
    assert_eq!(member(&c, "c1/p"), member(&c, "c2/p"));
    for p in ["c1/p", "c2/p"] {
        assert_eq!(
            prove_one(&mut c, p, cfg()).status,
            ProofStatus::Proved,
            "{p}"
        );
    }
    let p = prove_one(&mut c, "bad", generous());
    assert_ne!(p.status, ProofStatus::Proved, "{p:?}");
}
