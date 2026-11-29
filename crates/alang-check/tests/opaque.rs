//! Opaque types, generate-via and canonical-via in checking (L1).

mod common;

use std::time::Duration;

use alang_check::prove::prove_one;
use alang_check::{CheckConfig, CheckResult, Evidence, ProofStatus, Scope, Status, check};
use alang_interp::{Config, EvalOutcome, eval};
use alang_smt::mono;
use alang_store::Codebase;
use common::{cb, cfg};

/// `Bag` is opaque with both options; `Wr` only has canonical-via.
const TYPES: &str = "(def mk-bag (fn (xs) (Bag xs)))
(def bag-items (fn (b) (match b ((Bag xs) xs))))
(data Bag (opaque) (generate-via mk-bag) (canonical-via bag-items) (Bag (List Int)))
(def wr-n (fn (w) (match w ((Wr n) n))))
(data Wr (canonical-via wr-n) (Wr Int))
(def same (fn (x y) (eq x y)))";

const LAWS: &str = "(law in-bag (fn (b) (>= (length (bag-items b)) 0)))
(law in-bags (fn (bs) (match bs ((Nil) true) ((Cons b _) (>= (length (bag-items b)) 0)))))
(law eq-bags (fn (xs) (eq (mk-bag xs) (mk-bag xs))))
(law size-only (fn (xs) (eq (length (bag-items (mk-bag xs))) (length xs))))
(law wr-only (fn (n) (eq (wr-n (Wr n)) n)))
(law cmp-wr (fn (n) (eq (compare (Wr n) (Wr n)) 0)))
(law hash-wr (fn (n) (eq (hash (Wr n)) (hash (Wr n)))))
(law show-wr (fn (n) (eq (show (Wr n)) (show (Wr n)))))
(law eq-wrs (fn (n) (eq (Cons (Wr n) (Nil)) (Cons (Wr n) (Nil)))))
(law same-wr (fn (n) (same (Wr n) (Wr n))))";

fn codebase() -> Codebase {
    let mut c = cb(TYPES);
    c.define(LAWS).unwrap_or_else(|d| panic!("{d:?}"));
    c
}

/// Why the prover does not attempt law `name`, or None if it does.
fn declined(c: &mut Codebase, name: &str) -> Option<String> {
    let p = c
        .props()
        .unwrap()
        .into_iter()
        .find(|p| p.name == name)
        .unwrap();
    alang_smt::on_stack(move || mono::property(&*c, p.member, &p.name, None).err()).map(|n| n.0)
}

/// A4: an opaque input, or a structural builtin at a type that reaches canonical-via, is not
/// attempted; mentioning such a type otherwise is.
#[test]
fn opaque_inputs_and_canonical_eq_are_not_attempted() {
    let mut c = codebase();
    let mut why = |n: &str| declined(&mut c, n).unwrap_or_else(|| panic!("{n} is attempted"));
    assert_eq!(why("in-bag"), "uses opaque type Bag");
    // Through a container: the opaque type is named, not the container.
    assert_eq!(why("in-bags"), "uses opaque type Bag");
    assert_eq!(
        why("eq-bags"),
        "uses eq on Bag, which has canonical-via, in eq-bags"
    );
    assert_eq!(
        why("cmp-wr"),
        "uses compare on Wr, which has canonical-via, in cmp-wr"
    );
    assert_eq!(
        why("hash-wr"),
        "uses hash on Wr, which has canonical-via, in hash-wr"
    );
    assert_eq!(
        why("show-wr"),
        "uses show on Wr, which has canonical-via, in show-wr"
    );
    // Reached through a container's fields.
    assert_eq!(
        why("eq-wrs"),
        "uses eq on Wr, which has canonical-via, in eq-wrs"
    );
    // Instantiated inside a callee: the callee is named.
    assert_eq!(
        why("same-wr"),
        "uses eq on Wr, which has canonical-via, in same"
    );
    // Mentioning the types is fine: eq at Int.
    assert_eq!(declined(&mut c, "size-only"), None);
    assert_eq!(declined(&mut c, "wr-only"), None);
}

/// The same through `check`: canonical uses are not attempted, and mentioning the types is
/// proved. (Opaque inputs need the via harness to be sampled: Task 9, std's Map in Task 12.)
#[test]
fn check_does_not_prove_canonical_uses_and_proves_mentions() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = codebase();
    for n in ["eq-bags", "cmp-wr", "eq-wrs", "same-wr"] {
        let p = prove_one(&mut c, n, cfg());
        assert_eq!(p.status, ProofStatus::NotAttempted, "{n}: {p:?}");
        assert!(
            p.reason
                .as_deref()
                .unwrap_or_default()
                .contains("canonical-via"),
            "{n}: {p:?}"
        );
    }
    for n in ["size-only", "wr-only"] {
        let p = prove_one(&mut c, n, cfg());
        assert_eq!(p.status, ProofStatus::Proved, "{n}: {p:?}");
    }
}

// Task 9: generate-via inputs. std's Map is not opaque until Task 12, so these use `km.KMap`,
// a self-contained opaque map from Int keys: an association list kept sorted by key, with no
// key twice. Generated straight from its constructor it would break that invariant; through
// its generate-via it cannot. The std-Map versions are in alang-mcp's tests/std_opaque.rs.
const KMAP: &str = "(namespace km)
(def put (fn (k v xs) (match xs
  ((Nil) (Cons (Pair k v) (Nil)))
  ((Cons (Pair j w) r) (if (< k j) (Cons (Pair k v) xs) (if (eq k j) (Cons (Pair k v) r) (Cons (Pair j w) (put k v r))))))))
(def from-list (fn (ps) (match ps ((Nil) (KM (Nil))) ((Cons (Pair k v) r) (km-put k v (from-list r))))))
(def to-list (fn (m) (match m ((KM xs) xs))))
(def km-put (fn (k v m) (KM (put k v (to-list m)))))
(def km-size (fn (m) (length (to-list m))))
(def has (fn (k xs) (match xs ((Nil) false) ((Cons (Pair j _) r) (if (eq k j) true (has k r))))))
(def km-has (fn (k m) (has k (to-list m))))
(def sorted (fn (xs) (match xs ((Nil) true) ((Cons (Pair j _) r) (match r ((Nil) true) ((Cons (Pair i _) _) (if (< j i) (sorted r) false)))))))
(def km-valid (fn (m) (sorted (to-list m))))
(data (KMap v) (opaque) (generate-via from-list) (canonical-via to-list) (KM (List (Pair Int v))))";

fn kmap() -> Codebase {
    cb(KMAP)
}

fn by<'a>(rs: &'a [CheckResult], name: &str) -> &'a CheckResult {
    rs.iter()
        .find(|r| r.property == name)
        .unwrap_or_else(|| panic!("no result for {name}: {rs:?}"))
}

/// A per-trial timeout generous enough that a loaded machine cannot turn a verdict into a
/// timeout.
fn trial() -> alang_interp::Config {
    alang_interp::Config {
        timeout: Duration::from_secs(30),
        ..CheckConfig::default().trial
    }
}

fn exhaustive(time: Duration) -> CheckConfig {
    CheckConfig {
        time,
        exhaustive: true,
        trial: trial(),
        ..CheckConfig::default()
    }
}

/// Spec §9's review repros: properties over an opaque map get valid maps only.
#[test]
fn properties_over_maps_get_valid_maps() {
    let mut c = kmap();
    c.define(
        "(law valid (fn (m) (km.km-valid m)))
(law size-model (fn (m) (eq (km.km-size m) (length (km.to-list m)))))
(law has-round-trip (fn (m k v) (km.km-has k (km.km-put k v m))))
(law listed (fn (m) (eq (km.from-list (km.to-list m)) m)))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let cfg = CheckConfig {
        trials: 500,
        trial: trial(),
        ..CheckConfig::default()
    };
    let r = check(&mut c, &Scope::All, &cfg).unwrap();
    for n in ["valid", "size-model", "has-round-trip", "listed"] {
        assert_eq!(by(&r, n).status, Status::Passed, "{n}: {:?}", by(&r, n));
    }
}

#[test]
fn counterexamples_are_generate_via_source_and_paste_back() {
    let mut c = kmap();
    c.define("(law small (fn (m) (< (km.km-size m) 2)))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    let r = check(
        &mut c,
        &Scope::Named("small".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Failed, "{:?}", r[0]);
    let cx = r[0].counterexample.clone().unwrap().remove(0);
    assert!(cx.starts_with("(km.from-list "), "{cx}");
    // Pasted back, it is still a counterexample.
    let e = eval(&c, &format!("(< (km.km-size {cx}) 2)"), &Config::default()).unwrap();
    assert_eq!(e.outcome, EvalOutcome::Value("false".into()));
}

#[test]
fn an_opaque_input_without_generate_via_is_refused_with_a_hint() {
    let mut c = cb(
        "(namespace s)\n(data Sealed (opaque) (S Int))\n(def id : (-> Sealed Sealed) (fn (x) x))",
    );
    // x : s.Sealed, from s.id's type.
    let ds = c
        .define("(law sealed-ok (fn (x) (eq (s.id x) x)))")
        .unwrap_err();
    let d = ds
        .iter()
        .find(|d| d.code == "check.ungeneratable")
        .unwrap_or_else(|| panic!("{ds:?}"));
    assert!(d.message.contains("opaque"), "{}", d.message);
    let hint = d.hint.as_deref().unwrap();
    assert!(hint.contains("generate-via"), "{hint}");
    assert!(hint.contains("`s.Sealed`"), "{hint}");
}

#[test]
fn complete_follows_the_representation() {
    // The laws are in namespace `f` (as `f.flags`, `f.nums`), so they may match the
    // constructors (A9).
    let mut c = cb("(namespace f)
(def flag-of (fn (b) (Flag b)))
(data Flag (opaque) (generate-via flag-of) (Flag Bool))
(def num-of (fn (n) (Num n)))
(data Num (opaque) (generate-via num-of) (Num Int))
(law flags (fn (x) (match x ((Flag b) (if b true (not b))))))
(law nums (fn (x) (match x ((Num n) (eq n n)))))");
    let r = check(&mut c, &Scope::All, &exhaustive(Duration::from_secs(5))).unwrap();
    assert_eq!(by(&r, "f.flags").status, Status::Passed, "{r:?}");
    assert!(by(&r, "f.flags").evidence.is_some_and(Evidence::complete)); // R = Bool: every value
    assert!(!by(&r, "f.nums").evidence.is_some_and(Evidence::complete)); // R = Int: never
}

/// End to end: a property over an opaque input (`Bag`) runs through check, building each input
/// with `mk-bag`, and the prover does not attempt it.
#[test]
fn an_opaque_input_is_checked_and_not_proved() {
    let mut c = codebase();
    let r = check(
        &mut c,
        &Scope::Named("in-bag".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Passed, "{:?}", r[0]);
    assert!(r[0].trials > 1, "{:?}", r[0]);
    if alang_smt::test_solver().is_none() {
        return;
    }
    let p = prove_one(&mut c, "in-bag", cfg());
    assert_eq!(p.status, ProofStatus::NotAttempted, "{p:?}");
    assert_eq!(p.reason.as_deref(), Some("uses opaque type Bag"), "{p:?}");
}

/// A failing property over `Bag` shrinks to a pasteable `mk-bag` call.
#[test]
fn an_opaque_counterexample_is_a_generate_via_call() {
    let mut c = codebase();
    c.define("(law short-bag (fn (b) (< (length (bag-items b)) 1)))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    let r = check(
        &mut c,
        &Scope::Named("short-bag".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Failed, "{:?}", r[0]);
    let cx = r[0].counterexample.clone().unwrap().remove(0);
    assert_eq!(cx, "(mk-bag (Cons 0 (Nil)))");
}
