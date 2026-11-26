//! Proving properties with the solver (V5): proofs, refutations with replayed counterexamples,
//! mismatches, and the statuses of properties that are not proved.

mod common;

use std::time::Duration;

use alang_check::ProofStatus;
use alang_check::prove::{ProveConfig, prove_one};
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
