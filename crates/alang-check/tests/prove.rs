//! Proving properties with the solver (V5): proofs, refutations with replayed counterexamples,
//! mismatches, the statuses of properties that are not proved, and proving inside `check`:
//! cached proofs, assumptions, invalidation and the fallback to sampled evidence.

mod common;

use std::time::Duration;

use alang_check::prove::{ProveConfig, prove_one};
use alang_check::{CheckConfig, CheckResult, Evidence, ProofStatus, Scope, Status};
use common::{cb, cfg};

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
    let dir = tempfile::Builder::new()
        .prefix("alang-smt-dump-")
        .tempdir()
        .unwrap();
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
            dump: Some(dir.path().to_path_buf()),
            ..cfg()
        },
    );
    assert_eq!(p.status, ProofStatus::Unknown, "{p:?}");
    let reason = p.reason.unwrap();
    let (_, saved) = reason
        .split_once("; SMT saved to ")
        .unwrap_or_else(|| panic!("{reason}"));
    let path = std::path::Path::new(saved);
    assert_eq!(path.parent(), Some(dir.path()));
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
    // A mismatch is never cached: what is recorded is sampling's pass, and no proof.
    let rs = alang_check::cached(&c, "add-comm").unwrap();
    assert_eq!(rs[0].status, alang_check::Status::Passed);
    assert_eq!(rs[0].evidence, Some(alang_check::Evidence::Sampled));
    let member = c.props().unwrap()[0].member;
    assert!(c.proof_record(member, None).unwrap().is_none());
}

#[test]
fn a_dump_name_replaces_slashes_and_dots() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let dir = tempfile::Builder::new()
        .prefix("alang-smt-dump-spec-")
        .tempdir()
        .unwrap();
    let mut c = cb("(def geo.inc (fn (n) (+ n 1)))
(spec geo.inc : (-> Int Int) (prop grows (fn (n) (eq (geo.inc n) (+ 1 n)))))");
    let p = prove_one(
        &mut c,
        "geo.inc/grows",
        ProveConfig {
            sabotage: true,
            dump: Some(dir.path().to_path_buf()),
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

#[test]
fn induction_proves_list_and_tree_laws() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(data Tree (Leaf) (Node Tree Int Tree))
(def size (fn (t) (match t ((Leaf) 0) ((Node l _ r) (+ (+ (size l) 1) (size r))))))
(def mirror (fn (t) (match t ((Leaf) (Leaf)) ((Node l x r) (Node (mirror r) x (mirror l))))))
(law len-append (fn (a b) (eq (length (append a b)) (+ (length a) (length b)))))
(law append-assoc (fn (a b d) (eq (append (append a b) d) (append a (append b d)))))
(law mirror-size (fn (t) (eq (size (mirror t)) (size t))))");
    for (l, input) in [
        ("len-append", "a"),
        ("append-assoc", "a"),
        ("mirror-size", "t"),
    ] {
        let p = prove_one(&mut c, l, induction());
        assert_eq!(p.status, ProofStatus::Proved, "{l}: {p:?}");
        assert_eq!(p.method, Some(format!("induction on {input}")), "{l}");
        assert_eq!(p.reason, None, "{l}");
    }
}

#[test]
fn induction_over_mutually_recursive_data() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(data Tree (Node Int Forest))
(data Forest (FNil) (FCons Tree Forest))
(def tsize (fn (t) (match t ((Node _ f) (+ 1 (fsize f))))))
(def fsize (fn (f) (match f ((FNil) 0) ((FCons t r) (+ (tsize t) (fsize r))))))
(def fappend (fn (f g) (match f ((FNil) g) ((FCons t r) (FCons t (fappend r g))))))
(law fsize-append (fn (f g) (eq (fsize (fappend f g)) (+ (fsize f) (fsize g)))))");
    let p = prove_one(&mut c, "fsize-append", induction());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn a_property_using_a_local_helper_is_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def len2 (fn (xs) (letrec ((go (fn (ys) (match ys ((Nil) 0) ((Cons _ r) (+ 1 (go r))))))) (go xs))))
(law len2-is-length (fn (xs) (eq (len2 xs) (length xs))))");
    let p = prove_one(&mut c, "len2-is-length", induction());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

#[test]
fn induction_over_a_gadt_uses_only_its_possible_constructors() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // At `Expr Int` there is no BoolE or Same case; `If`'s condition, an `Expr Bool`, is split.
    let mut c = cb(
        "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool)))
  (Add : (-> (Expr Int) (Expr Int) (Expr Int))) (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a))))
  (Same : (-> (Expr Int) (Expr Int) (Expr Bool))))
(def ev : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) ((Add x y) (+ (ev x) (ev y)))
  ((If c a b) (if (ev c) (ev a) (ev b))) ((Same x y) (eq (ev x) (ev y))))))
(def ev-int : (-> (Expr Int) Int) (fn (e) (match e ((Lit n) n) ((Add x y) (+ (ev-int x) (ev-int y))) ((If c a b) (if (ev c) (ev-int a) (ev-int b))))))
(def swap : (-> (Expr Int) (Expr Int)) (fn (e) (match e ((Lit n) (Lit n)) ((Add x y) (Add (swap y) (swap x))) ((If c a b) (If c (swap a) (swap b))))))
(law ev-swap (fn (e) (eq (ev-int (swap e)) (ev-int e))))",
    );
    let p = prove_one(&mut c, "ev-swap", induction());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.method.as_deref(), Some("induction on e"));
}

#[test]
fn the_length_of_an_insert_is_proved_with_the_ground_hypothesis() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // V5.1 Task 10: with the generalised hypothesis `(forall ((y Int)) (prop y r))` z3 loops on
    // ilen's Cons case (no answer in 30 s); the ground `(prop x r)` alone proves it in about a
    // second, unloaded. icount was always proved, and still is. The budget is generous because
    // the machine may be loaded: without the ground query no budget suffices.
    let mut c = cb("(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))
(def count-of (fn (v xs) (match xs ((Nil) 0) ((Cons y r) (+ (if (eq v y) 1 0) (count-of v r))))))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(law ilen (fn (x xs) (eq (len (insert x xs)) (+ 1 (len xs)))))
(law icount (fn (v x xs) (eq (count-of v (insert x xs)) (+ (if (eq v x) 1 0) (count-of v xs)))))");
    // 60 s, though it normally takes a few: at 20 s ilen timed out once with other phases'
    // workspace tests running alongside.
    let t = ProveConfig {
        time: Duration::from_secs(60),
        ..cfg()
    };
    for l in ["ilen", "icount"] {
        let p = prove_one(&mut c, l, t.clone());
        assert_eq!(p.status, ProofStatus::Proved, "{l}: {p:?}");
        assert_eq!(p.method.as_deref(), Some("induction on xs"), "{l}");
    }
}

#[test]
fn a_true_law_needing_a_lemma_is_unknown_not_refuted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(def rev (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev r) (Cons x (Nil)))))))
(law rev-rev (fn (xs) (eq (rev (rev xs)) xs)))",
    );
    let p = prove_one(
        &mut c,
        "rev-rev",
        ProveConfig {
            time: Duration::from_secs(3),
            ..cfg()
        },
    );
    assert!(
        matches!(p.status, ProofStatus::Unknown | ProofStatus::Timeout),
        "{p:?}"
    );
    assert!(
        alang_check::cached(&c, "rev-rev").unwrap()[0]
            .counterexample
            .is_none()
    );
    // The last reason is the induction's: its Cons case needs a lemma.
    let why = p.reason.as_deref().unwrap();
    assert!(
        why.starts_with("induction on xs: case (Cons _ _): "),
        "{why}"
    );
    // Nothing is remembered either: a later check doesn't replay a counterexample.
    let member = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == "rev-rev")
        .unwrap()
        .member;
    assert!(c.counterexamples(member).unwrap().is_empty());
}

/// The induction tests' budget: the plain query gets its 500 ms cap, the cases the rest.
fn induction() -> ProveConfig {
    ProveConfig {
        time: Duration::from_secs(4),
        ..cfg()
    }
}

#[test]
fn a_false_law_the_plain_query_misses_is_never_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // False at 40 elements: the plain query's 375 ms are usually too short to build one, and
    // the induction's Cons case is then sat, which is neither a proof nor a counterexample:
    // nothing is recorded or remembered. A plain refutation is fine too; a proof never is.
    let mut c = cb("(law short (fn (xs) (< (length xs) 40)))");
    let p = prove_one(
        &mut c,
        "short",
        ProveConfig {
            time: Duration::from_millis(1500),
            ..cfg()
        },
    );
    assert_ne!(p.status, ProofStatus::Proved, "{p:?}");
    if p.status != ProofStatus::Refuted {
        let why = p.reason.as_deref().unwrap();
        assert!(
            why.starts_with("induction on xs: case (Cons _ _): "),
            "{p:?}"
        );
        assert!(
            alang_check::cached(&c, "short").unwrap()[0]
                .counterexample
                .is_none()
        );
        let member = c
            .props()
            .unwrap()
            .into_iter()
            .find(|p| p.name == "short")
            .unwrap()
            .member;
        assert!(c.counterexamples(member).unwrap().is_empty());
    }
}

// ---- proving inside `check`: evidence, caching, assumptions, invalidation ----

/// A `check` with proving: a generous call budget, `t` per property.
fn prove_cfg(t: Duration) -> CheckConfig {
    CheckConfig {
        time: Duration::from_secs(120),
        prove: Some(ProveConfig {
            time: t,
            ..ProveConfig::default()
        }),
        ..Default::default()
    }
}

fn named(c: &mut alang_store::Codebase, name: &str, cfg: &CheckConfig) -> CheckResult {
    let rs = alang_check::check(c, &Scope::Named(name.into()), cfg).unwrap();
    rs.into_iter().find(|r| r.property == name).unwrap()
}

fn member(c: &alang_store::Codebase, name: &str) -> alang_store::MemberRef {
    c.props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap()
        .member
}

#[test]
fn proofs_are_cached_and_shown_without_the_solver() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(law max-comm (fn (a b) (eq (max a b) (max b a))))");
    let r = named(&mut c, "max-comm", &prove_cfg(Duration::from_secs(20)));
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert_eq!(r.status_text(), "passed (proved)");
    let label = r.proof.as_ref().unwrap().solver.clone().unwrap();
    let row = c
        .proof_record(member(&c, "max-comm"), None)
        .unwrap()
        .unwrap();
    assert_eq!(
        (row.method.as_str(), row.solver.as_str()),
        ("smt", label.as_str())
    );
    assert_eq!(row.assumptions, "[]");
    // No solver at all now (`prove: None` never makes one): the cached proof still shows, in
    // plain check and in cached(), with its details.
    let plain = alang_check::check(&mut c, &Scope::All, &Default::default()).unwrap();
    let r = plain.iter().find(|r| r.property == "max-comm").unwrap();
    assert_eq!(r.evidence, Some(Evidence::Proved));
    assert_eq!(r.proof.as_ref().unwrap().solver.as_deref(), Some(&*label));
    assert_eq!(
        alang_check::cached(&c, "max-comm").unwrap()[0].evidence,
        Some(Evidence::Proved)
    );
    // A mutation's check (Touched, `prove: None`) shows it too.
    c.define("(def unrelated 1)").unwrap();
    let touched = Scope::touched([(alang_store::Kind::Law, "max-comm")]);
    let rs = alang_check::check(&mut c, &touched, &Default::default()).unwrap();
    assert_eq!(rs[0].status_text(), "passed (proved)");
    // The sampled record underneath is untouched: still sampling's evidence.
    let rec = c
        .check_record(member(&c, "max-comm"), None)
        .unwrap()
        .unwrap();
    assert_eq!(rec.evidence, "sampled");
}

#[test]
fn assumptions_are_recorded_and_unassume_drops_the_proof() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // std's division-based gcd (S-6), assumed total.
    let mut c = cb("(def gcd (fn (a b) (if (eq b 0) (abs a) (gcd b (% a b)))))
(assume-total gcd)
(law gcd-same (fn (a) (eq (gcd a 0) (abs a))))");
    let r = named(&mut c, "gcd-same", &prove_cfg(Duration::from_secs(20)));
    assert_eq!(
        r.status_text(),
        "passed (proved, assuming total: gcd)",
        "{r:?}"
    );
    let row = c
        .proof_record(member(&c, "gcd-same"), None)
        .unwrap()
        .unwrap();
    assert!(
        row.assumptions.starts_with(r#"[["gcd",""#),
        "{}",
        row.assumptions
    );
    c.unassume("gcd").unwrap();
    let after = alang_check::cached_all(&c).unwrap();
    assert!(
        after
            .iter()
            .filter(|r| r.property == "gcd-same")
            .all(|r| r.evidence != Some(Evidence::Proved)),
        "{after:?}"
    );
    // The same claim made again revalidates the proof (A15), with no solver.
    c.define("(assume-total gcd)").unwrap();
    let r = named(&mut c, "gcd-same", &Default::default());
    assert_eq!(
        r.status_text(),
        "passed (proved, assuming total: gcd)",
        "{r:?}"
    );
}

#[test]
fn changing_a_dependency_drops_the_proof() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(law max-comm (fn (a b) (eq (max a b) (max b a))))");
    let r = named(&mut c, "max-comm", &prove_cfg(Duration::from_secs(20)));
    assert_eq!(r.evidence, Some(Evidence::Proved));
    c.update("max", "(def max (fn (a b) (if (<= a b) b a)))")
        .unwrap();
    assert_ne!(
        alang_check::cached(&c, "max-comm").unwrap()[0].evidence,
        Some(Evidence::Proved)
    );
    let r = named(&mut c, "max-comm", &Default::default());
    assert_eq!(r.evidence, Some(Evidence::Sampled), "{r:?}");
}

#[test]
fn an_old_encoding_version_is_not_trusted() {
    // No solver needed: validity is the row alone.
    let mut c = cb("(law max-comm (fn (a b) (eq (max a b) (max b a))))");
    alang_check::check(&mut c, &Scope::All, &Default::default()).unwrap();
    let m = member(&c, "max-comm");
    let row = |encoding| alang_store::ProofRecord {
        prop: m,
        implementation: None,
        method: "smt".into(),
        solver: "z3 0".into(),
        encoding,
        assumptions: "[]".into(),
    };
    c.record_proof(&row(alang_smt::ENCODING_VERSION - 1))
        .unwrap();
    assert_ne!(
        alang_check::cached(&c, "max-comm").unwrap()[0].evidence,
        Some(Evidence::Proved)
    );
    c.record_proof(&row(alang_smt::ENCODING_VERSION)).unwrap();
    let r = &alang_check::cached(&c, "max-comm").unwrap()[0];
    assert_eq!(r.evidence, Some(Evidence::Proved));
    assert_eq!(r.proof.as_ref().unwrap().solver.as_deref(), Some("z3 0"));
}

#[test]
fn fallback_leaves_sampled_evidence_unchanged() {
    // For each reason: out of the fragment, unknown, timeout, no solver.
    // (z3 proves polynomial identities such as `*` associativity at once, so the timeout is the
    // 63-bit division identity, which it cannot prove in a minute.)
    if alang_smt::test_solver().is_none() {
        return;
    }
    let src =
        "(def rev (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev r) (Cons x (Nil)))))))
(law rev-rev (fn (xs) (eq (rev (rev xs)) xs)))
(law div-mod (fn (a b) (if (eq b 0) true (eq (+ (* (/ a b) b) (% a b)) a))))
(law show-same (fn (n) (eq (char->int #\\a) (char->int #\\a))))
(def name-len (fn (s) (string-length s)))
(law strs (fn (s) (eq (name-len s) (name-len s))))";
    let strip = |mut r: CheckResult| {
        r.proof = None;
        r
    };
    let generous = || CheckConfig {
        time: Duration::from_secs(120),
        ..Default::default()
    };
    let base: Vec<_> = {
        let mut c = cb(src);
        alang_check::check(&mut c, &Scope::All, &generous())
            .unwrap()
            .into_iter()
            .map(strip)
            .collect()
    };
    for (prove, want, statuses) in [
        (
            ProveConfig {
                time: Duration::from_millis(1),
                ..ProveConfig::default()
            },
            "div-mod",
            // A loaded machine may run out of time in a division obligation already.
            &[ProofStatus::Timeout, ProofStatus::NotAttempted][..],
        ),
        (
            ProveConfig {
                solver: Some("/nonexistent/z3".into()),
                ..ProveConfig::default()
            },
            "rev-rev",
            &[ProofStatus::NoSolver],
        ),
        (
            ProveConfig {
                time: Duration::from_secs(3),
                ..ProveConfig::default()
            },
            "strs",
            &[ProofStatus::NotAttempted],
        ),
        (
            ProveConfig {
                time: Duration::from_secs(3),
                ..ProveConfig::default()
            },
            "rev-rev",
            &[ProofStatus::Unknown, ProofStatus::Timeout],
        ),
    ] {
        let mut c = cb(src);
        let rs = alang_check::check(
            &mut c,
            &Scope::All,
            &CheckConfig {
                prove: Some(prove),
                ..generous()
            },
        )
        .unwrap();
        let r = rs.iter().find(|r| r.property == want).unwrap();
        let p = r.proof.as_ref().unwrap();
        assert!(statuses.contains(&p.status), "{want}: {p:?}");
        let unproved: Vec<_> = rs
            .into_iter()
            .filter(|r| r.evidence != Some(Evidence::Proved))
            .map(strip)
            .collect();
        for r in unproved {
            assert_eq!(
                Some(&r),
                base.iter().find(|b| b.property == r.property),
                "{}",
                r.property
            );
        }
        // Nothing unproved is cached as a proof.
        assert!(c.proof_record(member(&c, want), None).unwrap().is_none());
    }
}

#[test]
fn a_broken_encoder_is_a_mismatch_and_a_fallback() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(law add-comm (fn (a) (eq (+ a 1) (+ 1 a))))");
    let r = named(
        &mut c,
        "add-comm",
        &CheckConfig {
            prove: Some(ProveConfig {
                sabotage: true,
                time: Duration::from_secs(20),
                ..ProveConfig::default()
            }),
            ..prove_cfg(Duration::from_secs(20))
        },
    );
    assert_eq!(r.status, Status::Passed);
    assert_eq!(r.evidence, Some(Evidence::Sampled));
    let w = r
        .warnings
        .iter()
        .find(|w| w.code == "check.smt_mismatch")
        .unwrap_or_else(|| panic!("{r:?}"));
    let p = r.proof.as_ref().unwrap();
    assert_eq!(p.status, ProofStatus::Unknown);
    assert_eq!(p.reason.as_deref(), Some(w.message.as_str()));
    assert!(
        w.message.starts_with("the solver's counterexample (a = "),
        "{w:?}"
    );
    assert!(
        c.proof_record(member(&c, "add-comm"), None)
            .unwrap()
            .is_none()
    );
}

#[test]
fn a_proof_of_a_property_a_concrete_input_fails_is_a_mismatch() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // False everywhere, so sampling fails it at once; with `+` encoded as `-` it reads
    // (= (- a 1) (- a 1)), which the solver proves.
    let mut c = cb("(law off-by-two (fn (a) (eq (+ a 1) (- a 1))))");
    let r = named(
        &mut c,
        "off-by-two",
        &CheckConfig {
            prove: Some(ProveConfig {
                sabotage: true,
                time: Duration::from_secs(20),
                ..ProveConfig::default()
            }),
            ..prove_cfg(Duration::from_secs(20))
        },
    );
    // Sampling's verdict stands.
    assert_eq!(r.status, Status::Failed, "{r:?}");
    assert_eq!(r.fault, None);
    assert_eq!(r.evidence, Some(Evidence::Sampled));
    let w = r
        .warnings
        .iter()
        .find(|w| w.code == "check.smt_mismatch")
        .unwrap_or_else(|| panic!("{r:?}"));
    let p = r.proof.as_ref().unwrap();
    assert_eq!(p.status, ProofStatus::Unknown);
    assert_eq!(p.reason.as_deref(), Some(w.message.as_str()));
    assert!(
        w.message.starts_with(
            "the solver proved it, but it is false when run at (a = 0), so the SMT encoding is wrong (an alang bug); proof abandoned; "
        ),
        "{w:?}"
    );
    assert!(
        c.proof_record(member(&c, "off-by-two"), None)
            .unwrap()
            .is_none()
    );
}

#[test]
fn a_cached_proof_that_a_failing_input_contradicts_is_a_mismatch_and_forgotten() {
    // No solver needed: a (planted) proof row of a law that fails when run.
    let mut c = cb("(law small (fn (n) (< n 5)))");
    let r = named(&mut c, "small", &Default::default());
    assert_eq!(r.status, Status::Failed);
    let m = member(&c, "small");
    c.record_proof(&alang_store::ProofRecord {
        prop: m,
        implementation: None,
        method: "smt".into(),
        solver: "z3 0".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    })
    .unwrap();
    let shows_mismatch = |r: &CheckResult| {
        assert_eq!(r.status, Status::Failed, "{r:?}");
        assert_ne!(r.evidence, Some(Evidence::Proved));
        let w = r
            .warnings
            .iter()
            .find(|w| w.code == "check.smt_mismatch")
            .unwrap_or_else(|| panic!("{r:?}"));
        assert!(
            w.message.starts_with(
                "a cached proof (smt with z3 0) says it holds, but it is false when run at (n = 5)"
            ),
            "{w:?}"
        );
        assert_eq!(r.proof.as_ref().unwrap().status, ProofStatus::Unknown);
    };
    // cached() reports it without changing anything; check forgets the row.
    shows_mismatch(&alang_check::cached(&c, "small").unwrap()[0]);
    assert!(c.proof_record(m, None).unwrap().is_some());
    shows_mismatch(&named(&mut c, "small", &Default::default()));
    assert!(c.proof_record(m, None).unwrap().is_none());
    let r = named(&mut c, "small", &Default::default());
    assert!(r.warnings.is_empty(), "{r:?}");
    assert_eq!(r.proof, None);
}

#[test]
fn a_proof_by_another_solver_is_proved_again() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let src =
        "(def rev (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (append (rev r) (Cons x (Nil)))))))
(law rev-rev (fn (xs) (eq (rev (rev xs)) xs)))
(law max-comm (fn (a b) (eq (max a b) (max b a))))";
    let mut c = cb(src);
    alang_check::check(&mut c, &Scope::All, &Default::default()).unwrap();
    let old = |m| alang_store::ProofRecord {
        prop: m,
        implementation: None,
        method: "smt".into(),
        solver: "z3 0.0".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    };
    let (mc, rr) = (member(&c, "max-comm"), member(&c, "rev-rev"));
    c.record_proof(&old(mc)).unwrap();
    c.record_proof(&old(rr)).unwrap();
    // Without proving, both rows count.
    for r in alang_check::check(&mut c, &Scope::All, &Default::default()).unwrap() {
        assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    }
    // With proving, both are proved again: max-comm's row is replaced with the running
    // solver's label (in its own call, with a generous budget); rev-rev (which needs a lemma)
    // is not proved, so its row is dropped.
    let mcr = named(&mut c, "max-comm", &prove_cfg(Duration::from_secs(20)));
    assert_eq!(
        mcr.proof.as_ref().unwrap().status,
        ProofStatus::Proved,
        "{mcr:?}"
    );
    let label = mcr.proof.as_ref().unwrap().solver.clone().unwrap();
    assert_ne!(label, "z3 0.0");
    assert_eq!(c.proof_record(mc, None).unwrap().unwrap().solver, label);
    let rrr = named(&mut c, "rev-rev", &prove_cfg(Duration::from_secs(3)));
    assert_eq!(rrr.evidence, Some(Evidence::Sampled), "{rrr:?}");
    assert!(
        matches!(
            rrr.proof.as_ref().unwrap().status,
            ProofStatus::Unknown | ProofStatus::Timeout
        ),
        "{rrr:?}"
    );
    assert!(c.proof_record(rr, None).unwrap().is_none());
}

#[test]
fn a_proof_by_another_solver_not_attempted_now_is_forgotten() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // Sampling never reaches the zero divisor; the running solver finds it (A1), so the law
    // is not attempted, and another solver's proof of it is forgotten (A15).
    let mut c = cb("(law rare-div (fn (n) (eq (if (eq n 12345678) (/ 1 (- n 12345678)) 0) 0)))");
    alang_check::check(&mut c, &Scope::All, &Default::default()).unwrap();
    let m = member(&c, "rare-div");
    let old = alang_store::ProofRecord {
        prop: m,
        implementation: None,
        method: "smt".into(),
        solver: "z3 0.0.1".into(),
        encoding: alang_smt::ENCODING_VERSION,
        assumptions: "[]".into(),
    };
    c.record_proof(&old).unwrap();
    // With no solver to compare it with, the proof stands.
    let none = CheckConfig {
        prove: Some(ProveConfig {
            solver: Some("none".into()),
            ..ProveConfig::default()
        }),
        ..prove_cfg(Duration::from_secs(20))
    };
    let r = named(&mut c, "rare-div", &none);
    assert_eq!(
        r.proof.as_ref().unwrap().status,
        ProofStatus::Proved,
        "{r:?}"
    );
    assert_eq!(r.evidence, Some(Evidence::Proved), "{r:?}");
    assert!(c.proof_record(m, None).unwrap().is_some());
    let r = named(&mut c, "rare-div", &prove_cfg(Duration::from_secs(20)));
    let p = r.proof.as_ref().unwrap();
    assert_eq!(p.status, ProofStatus::NotAttempted, "{r:?}");
    assert!(
        p.reason
            .as_deref()
            .unwrap()
            .starts_with("possible division by zero at rare-div"),
        "{r:?}"
    );
    assert_eq!(r.evidence, Some(Evidence::Sampled), "{r:?}");
    assert!(c.proof_record(m, None).unwrap().is_none());
}

#[test]
fn a_refutation_in_check_turns_a_sampled_pass_into_a_failure() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // One trial: sampling misses INT_MIN, where abs wraps.
    let law = "(law abs-nonneg (fn (n) (>= (abs n) 0)))";
    let one = |cfg: CheckConfig| CheckConfig { trials: 1, ..cfg };
    let sampled = named(&mut cb(law), "abs-nonneg", &one(Default::default()));
    assert_eq!(sampled.status, Status::Passed, "{sampled:?}");
    let mut c = cb(law);
    let r = named(
        &mut c,
        "abs-nonneg",
        &one(prove_cfg(Duration::from_secs(20))),
    );
    assert_eq!(r.status, Status::Failed, "{r:?}");
    assert_eq!(r.fault, None);
    assert_eq!(
        r.counterexample.as_deref(),
        Some(&["-4611686018427387904".to_string()][..])
    );
    // Sampling's trials and evidence; the proof says how it was found.
    assert_eq!((r.seed, r.trials), (sampled.seed, sampled.trials));
    assert_eq!(r.evidence, Some(Evidence::Sampled));
    let p = r.proof.as_ref().unwrap();
    assert_eq!(p.status, ProofStatus::Refuted);
    assert_eq!(p.method.as_deref(), Some("smt"));
    // Recorded and remembered like a sampled failure.
    let cached = &alang_check::cached(&c, "abs-nonneg").unwrap()[0];
    assert_eq!(cached.status, Status::Failed);
    assert_eq!(cached.counterexample, r.counterexample);
    assert_eq!(
        c.counterexamples(member(&c, "abs-nonneg")).unwrap().len(),
        1
    );
}

#[test]
fn a_sabotaged_encoding_never_stores_a_proof() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // max-comm has no `+`, so the sabotaged encoding still proves it; the proof is shown but
    // not kept.
    let mut c = cb("(law max-comm (fn (a b) (eq (max a b) (max b a))))");
    let r = named(
        &mut c,
        "max-comm",
        &CheckConfig {
            prove: Some(ProveConfig {
                sabotage: true,
                time: Duration::from_secs(20),
                ..ProveConfig::default()
            }),
            ..prove_cfg(Duration::from_secs(20))
        },
    );
    assert_eq!(
        r.proof.as_ref().unwrap().status,
        ProofStatus::Proved,
        "{r:?}"
    );
    assert!(
        c.proof_record(member(&c, "max-comm"), None)
            .unwrap()
            .is_none()
    );
    let r = named(&mut c, "max-comm", &Default::default());
    assert_eq!(r.evidence, Some(Evidence::Sampled), "{r:?}");
}

/// Captures read at the right indices (LR1): `go` captures a parameter, a `let` binder and a
/// match binder, and the letrec's body calls it under a `let` and a match binder of its own.
/// Each capture has its own weight, so a capture read at a wrong index changes the sum: each
/// true law is proved and its off-by-one twin refuted (with a replayed counterexample).
#[test]
fn letrec_captures_are_read_at_their_own_indices() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let cap = "(def cap (fn (k xs) (let ((a (+ k 1))) (match xs ((Nil) 0) ((Cons y r)
  (letrec ((go (fn (zs n) (match zs ((Nil) (+ n (+ k (+ (* 100 a) (* 10000 y))))) ((Cons z q) (go q (+ n z)))))))
    (let ((b 7)) (match r ((Nil) (go r b)) ((Cons w _) (+ (go r (* 1000000 w)) (+ b (* 100000 a))))))))))))";
    let mut c = cb(&format!(
        "{cap}
(law cap-two (eq (cap 3 (Cons 5 (Cons 7 (Nil)))) 7450417))
(law cap-two-off (eq (cap 3 (Cons 5 (Cons 7 (Nil)))) 7450418))
(law cap-one (eq (cap 3 (Cons 5 (Nil))) 50410))
(law cap-one-off (eq (cap 3 (Cons 5 (Nil))) 50411))
(law cap-k (fn (k) (eq (cap k (Cons 5 (Nil))) (+ 50107 (* 101 k)))))
(law cap-k-off (fn (k) (eq (cap k (Cons 5 (Nil))) (+ 50107 (* 100 k)))))"
    ));
    // The interpreter agrees with the expected sums.
    for (e, v) in [
        ("(cap 3 (Cons 5 (Cons 7 (Nil))))", "7450417"),
        ("(cap 3 (Cons 5 (Nil)))", "50410"),
    ] {
        let r = alang_interp::eval(&c, e, &Default::default()).unwrap();
        assert_eq!(r.outcome, alang_interp::EvalOutcome::Value(v.into()), "{e}");
    }
    for (l, want) in [
        ("cap-two", ProofStatus::Proved),
        ("cap-two-off", ProofStatus::Refuted),
        ("cap-one", ProofStatus::Proved),
        ("cap-one-off", ProofStatus::Refuted),
        ("cap-k", ProofStatus::Proved),
        ("cap-k-off", ProofStatus::Refuted),
    ] {
        let p = prove_one(&mut c, l, cfg());
        assert_eq!(p.status, want, "{l}: {p:?}");
    }
}

/// An inner member calling an outer one (LR1): `inner` lives in `outer`'s body and calls it
/// back. The recursion is on Int, so `walk` may diverge, and `assume-total` (which covers only
/// top-level definitions) doesn't make its members liftable.
#[test]
fn an_inner_member_calling_an_outer_one_is_not_attempted_even_assuming_total() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(def walk (fn (k n) (letrec ((outer (fn (m) (if (<= m 0) k (letrec ((inner (fn (j) (outer (- j 1))))) (inner m)))))) (outer n))))
(law walk-3 (fn (k) (eq (walk k 3) k)))
(law walk-3-off (fn (k) (eq (walk k 3) (+ k 1))))",
    );
    let p = prove_one(&mut c, "walk-3", cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert_eq!(
        p.reason.as_deref(),
        Some("may not terminate: walk"),
        "{p:?}"
    );
    c.define("(assume-total walk)").unwrap();
    for l in ["walk-3", "walk-3-off"] {
        let p = prove_one(&mut c, l, cfg());
        assert_eq!(p.status, ProofStatus::NotAttempted, "{l}: {p:?}");
        assert_eq!(
            p.reason.as_deref(),
            Some(
                "may not terminate: a local function in walk (assume-total covers only \
                 top-level definitions)"
            ),
            "{l}: {p:?}"
        );
    }
}

/// `assume-total` of a definition whose local group isn't structural (LR1 §2): lifting `bad`
/// would assert `bad(k) = 1 + bad(k)`, an inconsistent equation that proves anything, here a
/// false law. It is not attempted.
#[test]
fn assume_total_does_not_lift_a_divergent_local_group() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(
        "(def f (fn (n) (letrec ((bad (fn (k) (+ 1 (bad k))))) (if (>= (* n n) 0) 0 (bad n)))))
(assume-total f)
(law r4 (fn (a b c) (if (eq (+ (* a 1000003) b) (+ c 77777777777)) (eq (f a) 1) true)))",
    );
    let p = prove_one(&mut c, "r4", cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert_eq!(
        p.reason.as_deref(),
        Some(
            "may not terminate: a local function in f (assume-total covers only top-level \
             definitions)"
        ),
        "{p:?}"
    );
    let r = named(&mut c, "r4", &prove_cfg(Duration::from_secs(20)));
    assert!(!r.status_text().contains("proved"), "{r:?}");
}

/// A local group in a function argument (V5.1 P-1 with LR1). `h` is assumed total, and its own
/// `div` sits on `g`'s row, which absorbs the lambda's: `r` has no `div`, though `bad`'s group
/// isn't structural. Lifting `bad` would assert `bad(k) = 1 + bad(k)`, so a group in an argument
/// whose row already has `div` is not lifted, even a structural one (`inc-h`): rows are erased,
/// so nothing tells one group from another. Passed to `ap`, which has no `div`, a group is.
/// `r`'s guard (as in `assume_total_does_not_lift_a_divergent_local_group`) keeps a concrete run
/// from failing it first, so without the decline the solver is asked.
///
/// Since fix/letrec-div the type checker gives `r` `div` from `bad`'s group, so `r` is declined
/// before mono walks it, and mono's decline is defence in depth there (more so since
/// fix/assume-total-args: an argument's `div` reaches the caller). `inc-h`'s structural group
/// has no `div`, so it still reaches mono's decline.
#[test]
fn assume_total_of_a_callee_does_not_lift_a_group_in_its_argument() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def h (fn (g n) (if (eq n n) (g n) (h g n))))
(assume-total h)
(def ap (fn (g n) (g n)))
(law r (fn (a b c) (if (eq (+ (* a 1000003) b) (+ c 77777777777))
  (eq (h (fn (x) (letrec ((bad (fn (k) (+ 1 (bad k))))) (if (>= (* x x) 0) 0 (bad x)))) a) 1)
  true)))
(law inc-h (fn (a) (eq (h (fn (x) (letrec ((inc (fn (y) (+ y 1)))) (inc x))) a) (+ a 1))))
(law inc-ap (fn (a) (eq (ap (fn (x) (letrec ((inc (fn (y) (+ y 1)))) (inc x))) a) (+ a 1))))");
    let p = prove_one(&mut c, "r", cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert_eq!(p.reason.as_deref(), Some("may not terminate: r"), "{p:?}");
    let p = prove_one(&mut c, "inc-h", cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert_eq!(
        p.reason.as_deref(),
        Some(
            "may not terminate: a local function in inc-h (assume-total covers only top-level \
             definitions)"
        ),
        "{p:?}"
    );
    let p = prove_one(&mut c, "inc-ap", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

/// A recursive call inside a function argument whose `div` an assumed-total callee absorbs
/// (V5.1 P-1 with LR1): the call may close a cycle that nothing says terminates.
/// Since fix/assume-total-args an argument's `div` reaches the caller, so mono's decline is
/// defence in depth: a real cycle reaches it only under a user's `assume-total` on its own
/// function (`r5`, which is no cycle, reaches it too).
/// - `r2`: `bad`'s group is outside the lambda; its recursive call is inside it. Since
///   fix/letrec-div the type checker gives `r2` `div` from `bad`'s group, so mono's decline is
///   defence in depth there.
/// - `r5`: `ln`'s group is structural, so the type checker gives `r5` no `div`, and its call
///   from the lambda reaches mono's decline. The decline is conservative: `r5` is true.
/// - `r3`, `bad2`: the cycle's only non-structural edge is inside the lambda. The type checker
///   still gives the law and `bad2` `div`, so they are not attempted before mono walks them.
///   Once `bad2` is assumed total, its call of itself in the lambda is refused all the same.
/// - `own`: the lambda reaches `h` through `ap2`. Since fix/assume-total-args `h` passes its
///   argument's `div` on to `ap2`'s caller, so `ap2`'s parameter row has no `div` and the lambda
///   isn't div-absorbed: its call of `own` is declined because the call leaves `own`'s result
///   type open (`types it cannot follow`).
/// - `bad2a`, `bad8`: the same cycle, by a call of `bad2a` and by `bad8` passed to `h` as a
///   function argument. Without `assume-total` they show that the type checker gives them `div`
///   today. Once `bad8` is assumed total, its own group passed as a function argument in the
///   lambda is refused too (defence in depth).
#[test]
fn a_recursive_call_in_an_absorbed_function_argument_is_not_attempted() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def h (fn (g n) (if (eq n n) (g n) (h g n))))
(assume-total h)
(def ap2 (fn (g n) (h g n)))
(law r2 (fn (a b c) (if (eq (+ (* a 1000003) b) (+ c 77777777777))
  (letrec ((bad (fn (k) (+ 1 (bad k))))) (eq (h (fn (x) (if (>= (* x x) 0) 0 (bad x))) a) 1))
  true)))
(law r3 (fn (a b c) (if (eq (+ (* a 1000003) b) (+ c 77777777777))
  (letrec ((bad (fn (k) (h (fn (x) (+ 1 (bad x))) k)))) (eq (bad a) 0)) true)))
(def bad2 (fn (k) (h (fn (x) (+ 1 (bad2 x))) k)))
(law r4 (fn (a b c) (if (eq (+ (* a 1000003) b) (+ c 77777777777)) (eq (bad2 a) 0) true)))
(def own (fn (k) (ap2 (fn (x) (own x)) k)))
(assume-total own)
(law r6 (fn (a b c) (if (eq (+ (* a 1000003) b) (+ c 77777777777)) (eq (own a) 1) true)))
(def bad2a : (-> Int Int) (fn (k) (h (fn (x) (+ 1 (bad2a x))) k)))
(law r7 (fn (a b c) (if (eq (+ (* a 1000003) b) (+ c 77777777777)) (eq (bad2a a) 0) true)))
(def bad8 : (-> Int Int) (fn (k) (h (fn (x) (+ 1 (h bad8 x))) k)))
(law r9 (fn (a b c) (if (eq (+ (* a 1000003) b) (+ c 77777777777)) (eq (bad8 a) 0) true)))
(law r5 (fn (a xs) (letrec ((ln (fn (ys) (match ys ((Nil) 0) ((Cons _ t) (+ 1 (ln t)))))))
  (eq (h (fn (x) (ln xs)) a) (ln xs)))))");
    let absorbed = |who: &str| {
        format!(
            "may not terminate: a recursive call in a function argument whose div a callee's \
             parameter absorbs, in {who}"
        )
    };
    let reason = |c: &mut alang_store::Codebase, l: &str| {
        let p = prove_one(c, l, cfg());
        assert_eq!(p.status, ProofStatus::NotAttempted, "{l}: {p:?}");
        p.reason.unwrap()
    };
    assert_eq!(reason(&mut c, "r2"), "may not terminate: r2");
    assert_eq!(reason(&mut c, "r5"), absorbed("r5"));
    assert_eq!(reason(&mut c, "r3"), "may not terminate: r3");
    assert_eq!(reason(&mut c, "r4"), "may not terminate: bad2");
    assert_eq!(reason(&mut c, "r6"), "types it cannot follow in own");
    c.define("(assume-total bad2)").unwrap();
    assert_eq!(reason(&mut c, "r4"), absorbed("bad2"));
    // The type checker gives `bad2a` and `bad8` `div` today, so mono declines them on that.
    assert_eq!(reason(&mut c, "r7"), "may not terminate: bad2a");
    assert_eq!(reason(&mut c, "r9"), "may not terminate: bad8");
    c.define("(assume-total bad8)").unwrap();
    assert_eq!(reason(&mut c, "r9"), absorbed("bad8"));
}
