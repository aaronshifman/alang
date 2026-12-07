//! Opaque types, generate-via and canonical-via in checking (L1).

mod common;

use std::time::Duration;

use alang_check::prove::{attempt_one, prove_one};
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
(law bag-again (fn (b) (eq (bag-items (mk-bag (bag-items b))) (bag-items b))))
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

/// A4: an input holding an opaque type inside another type, or a structural builtin at a type
/// that reaches canonical-via, is not attempted; mentioning such a type otherwise is, and so
/// (V5.1 item 2) is a top-level opaque input, through its generate-via.
#[test]
fn nested_opaque_inputs_and_canonical_eq_are_not_attempted() {
    let mut c = codebase();
    assert_eq!(declined(&mut c, "in-bag"), None);
    let mut why = |n: &str| declined(&mut c, n).unwrap_or_else(|| panic!("{n} is attempted"));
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

/// V5.1 P-1: a structural builtin passed as a function argument at such a type is refused with
/// the reason a direct call gives.
#[test]
fn canonical_builtins_as_function_arguments_are_not_attempted() {
    let mut c = codebase();
    c.define(
        "(def ap1 (fn (f x) (f x)))
(def ap2 (fn (f x y) (f x y)))
(law eq-arg (fn (n) (ap2 eq (Wr n) (Wr n))))
(law cmp-arg (fn (n) (eq (ap2 compare (Wr n) (Wr n)) 0)))
(law hash-arg (fn (n) (eq (ap1 hash (Wr n)) (ap1 hash (Wr n)))))
(law show-arg (fn (n) (eq (ap1 show (Wr n)) (ap1 show (Wr n)))))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    for (law, op) in [
        ("eq-arg", "eq"),
        ("cmp-arg", "compare"),
        ("hash-arg", "hash"),
        ("show-arg", "show"),
    ] {
        assert_eq!(
            declined(&mut c, law).as_deref(),
            Some(format!("uses {op} on Wr, which has canonical-via, in {law}").as_str())
        );
    }
}

/// The same through `check`: canonical uses are not attempted, and mentioning the types is
/// proved. (Opaque inputs are sampled through the via harness.)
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

// Generate-via inputs. alang-check cannot depend on std (it comes with alang-mcp), so these
// use `km.KMap`, a self-contained opaque map from Int keys: an association list kept sorted by key, with no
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
    assert_eq!(
        d.hint.as_deref().unwrap(),
        "`s.Sealed` is opaque and declares no generate-via: add `(generate-via f)` to it, or take `Int` (the fields of `s.S`) and build the value inside the property with its API in `s` (its constructors work only there)"
    );
    // Several constructors, inside another type: each is named with its fields.
    c.define("(namespace s)\n(data (Two a) (opaque) (One) (More a Int))\n(def two-id : (forall (a) (-> (Pair (Two a) Int) (Pair (Two a) Int))) (fn (x) x))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    let ds = c
        .define("(law twos-ok (fn (x) (eq (s.two-id x) x)))")
        .unwrap_err();
    let d = ds
        .iter()
        .find(|d| d.code == "check.ungeneratable")
        .unwrap_or_else(|| panic!("{ds:?}"));
    assert_eq!(
        d.hint.as_deref().unwrap(),
        "`s.Two` is opaque and declares no generate-via: add `(generate-via f)` to it, or take the fields of one of its constructors (`(s.One)`, `(s.More a Int)`) and build the value inside the property with its API in `s` (its constructors work only there)",
        "{}",
        d.message
    );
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
/// with `mk-bag`, and the prover proves it over `mk-bag`'s input (V5.1 item 2).
#[test]
fn an_opaque_input_is_checked_and_proved_through_generate_via() {
    let mut c = codebase();
    let r = check(
        &mut c,
        &Scope::Named("bag-again".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Passed, "{:?}", r[0]);
    assert!(r[0].trials > 1, "{:?}", r[0]);
    if alang_smt::test_solver().is_none() {
        return;
    }
    let p = prove_one(&mut c, "bag-again", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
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

/// `Bag` keeps its items sorted, so the round trip is the identity; `Bad` adds a 0 each time.
const ROUND_TRIPS: &str = "(namespace b)
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def bag-of (fn (xs) (Bag (sort xs))))
(def bag-items (fn (b) (match b ((Bag xs) xs))))
(data Bag (opaque) (generate-via bag-of) (canonical-via bag-items) (Bag (List Int)))
(def bad-of (fn (xs) (Bad (Cons 0 xs))))
(def bad-items (fn (b) (match b ((Bad xs) xs))))
(data Bad (opaque) (generate-via bad-of) (canonical-via bad-items) (Bad (List Int)))
(def only-of (fn (xs) (Only xs)))
(data Only (opaque) (generate-via only-of) (Only (List Int)))";

/// A8: each type with both options has a checked round-trip law, `T/round-trip`.
#[test]
fn every_type_with_both_options_has_a_round_trip_law() {
    let mut c = cb(ROUND_TRIPS);
    let r = check(&mut c, &Scope::All, &CheckConfig::default()).unwrap();
    assert_eq!(by(&r, "b.Bag/round-trip").status, Status::Passed);
    // f (g v) adds another 0, so the round trip is not the identity.
    assert_eq!(by(&r, "b.Bad/round-trip").status, Status::Failed);
    // Its failure replays by the law's name.
    alang_check::replay(&c, "b.Bad/round-trip", None).unwrap_or_else(|d| panic!("{d:?}"));
    // Only a type with both options has one.
    assert!(!r.iter().any(|r| r.property.starts_with("b.Only")), "{r:?}");
    // By name, through the type or the law.
    let named = |c: &mut Codebase, n: &str| {
        check(c, &Scope::Named(n.into()), &CheckConfig::default())
            .unwrap_or_else(|d| panic!("{d:?}"))
    };
    let by_type = named(&mut c, "b.Bag");
    assert_eq!(by_type.len(), 1, "{by_type:?}");
    assert_eq!(by_type[0].property, "b.Bag/round-trip");
    let again = named(&mut c, "b.Bag/round-trip");
    assert_eq!(again[0].status, Status::Passed);
    // Cached by hash: nothing is stale, and the cache alone knows the result.
    let stale = check(&mut c, &Scope::Stale, &CheckConfig::default()).unwrap();
    assert!(stale.is_empty(), "{stale:?}");
    let cached = alang_check::cached(&c, "b.Bag").unwrap();
    assert_eq!(cached[0].status, Status::Passed, "{cached:?}");
    // Other names are refused as before; the law is not a definition.
    for n in ["b.Only", "b.Only/round-trip", "b.Bag/nope"] {
        let e = check(&mut c, &Scope::Named(n.into()), &CheckConfig::default()).unwrap_err();
        assert_eq!(e.code, "store.not_found", "{n}: {e:?}");
    }
    let e = check(
        &mut c,
        &Scope::Named("b.Only/round-trip".into()),
        &CheckConfig::default(),
    )
    .unwrap_err();
    assert!(
        e.hint
            .unwrap()
            .contains("both generate-via and canonical-via")
    );
    assert!(
        c.ls("b")
            .unwrap()
            .iter()
            .all(|i| !i.name.contains("round-trip"))
    );
}

/// A8: the law's hash names f and g, so its record moves when one does: a new f is unchecked
/// until the law runs again.
#[test]
fn a_round_trip_law_moves_with_its_functions() {
    let mut c = cb(ROUND_TRIPS);
    check(
        &mut c,
        &Scope::Named("b.Bag".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    c.update(
        "b.bag-of",
        "(namespace b)\n(def bag-of (fn (ys) (Bag (sort (sort ys)))))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let cached = alang_check::cached(&c, "b.Bag/round-trip").unwrap();
    assert_eq!(cached[0].status, Status::Unchecked, "{cached:?}");
    let stale = check(&mut c, &Scope::Stale, &CheckConfig::default()).unwrap();
    assert_eq!(by(&stale, "b.Bag/round-trip").status, Status::Passed);
    // Now it breaks the round trip.
    c.update(
        "b.bag-of",
        "(namespace b)\n(def bag-of (fn (ys) (Bag (Cons 1 (sort ys)))))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let r = check(
        &mut c,
        &Scope::Named("b.Bag".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Failed, "{r:?}");
}

/// `Out`'s round trip compares `In`s through `in-n`, which its law's hash does not name.
const NESTED: &str = "(namespace w)
(def in-n (fn (i) (match i ((In n) n))))
(data In (canonical-via in-n) (In Int))
(def out-of (fn (xs) (Out xs)))
(def out-items (fn (o) (match o ((Out xs) xs))))
(data Out (opaque) (generate-via out-of) (canonical-via out-items) (Out (List In)))";

/// A1.4 for the round-trip law: a via function it reaches only through a type moves, the
/// law's hash stays, and its record is dropped.
#[test]
fn a_round_trip_law_is_stale_when_a_nested_via_function_moves() {
    let mut c = cb(NESTED);
    let r = check(
        &mut c,
        &Scope::Named("w.Out".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Passed, "{r:?}");
    c.update(
        "w.in-n",
        "(namespace w)\n(def in-n (fn (i) (match i ((In n) (+ n 0)))))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let cached = alang_check::cached(&c, "w.Out").unwrap();
    assert_eq!(cached[0].status, Status::Unchecked, "{cached:?}");
}

/// The same when the law ran on a snapshot (as MCP's check does) and its record was merged
/// back: the image learns the law's dependencies too.
#[test]
fn a_merged_round_trip_record_is_dropped_when_a_nested_via_function_moves() {
    let mut c = cb(NESTED);
    let mut snap = c.snapshot().unwrap();
    let before = snap.cache_rows().unwrap();
    let r = check(
        &mut snap,
        &Scope::Named("w.Out".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Passed, "{r:?}");
    let delta = snap.cache_rows().unwrap().since(&before);
    alang_check::absorb(&mut c, &delta).unwrap();
    let cached = alang_check::cached(&c, "w.Out").unwrap();
    assert_eq!(cached[0].status, Status::Passed, "{cached:?}");
    c.update(
        "w.in-n",
        "(namespace w)\n(def in-n (fn (i) (match i ((In n) (+ n 0)))))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let cached = alang_check::cached(&c, "w.Out").unwrap();
    assert_eq!(cached[0].status, Status::Unchecked, "{cached:?}");
}

/// A remembered input built through a generate-via the type no longer has (a twin with another
/// generate-via now ranks first, A1.5) is stale: it is skipped, not reported as an internal
/// failure, and the failure is found again through the current one.
#[test]
fn a_remembered_input_through_an_old_generate_via_is_skipped() {
    let mut c = cb("(namespace m)
(def mk (fn (n) (Bag n)))
(def val (fn (x) (match x ((Bag n) n))))
(data Bag (opaque) (generate-via mk) (Bag Int))");
    c.define("(law small (fn (x) (< (m.val x) 3)))").unwrap();
    let r = check(
        &mut c,
        &Scope::Named("small".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(
        r[0].counterexample.as_deref(),
        Some(&["(m.mk 3)".to_string()][..])
    );
    c.define("(namespace a)\n(def mk (fn (n) (Bag (+ n 0))))\n(data Bag (opaque) (generate-via mk) (Bag Int))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    let r = check(
        &mut c,
        &Scope::Named("small".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Failed, "{:?}", r[0]);
    assert_eq!(r[0].fault, None, "{:?}", r[0]);
    assert_eq!(
        r[0].counterexample.as_deref(),
        Some(&["(a.mk 3)".to_string()][..])
    );
}

/// A generate-via function that reads a top-level constant: the harness runs it after the
/// entry, with the globals there.
#[test]
fn a_generate_via_function_reads_a_top_level_constant() {
    let mut c = cb("(namespace k)
(def offset (+ 999 1))
(def mk (fn (b) (Box (if b offset offset))))
(def get (fn (x) (match x ((Box n) n))))
(data Box (opaque) (generate-via mk) (Box Int))");
    c.define("(law offset-read (fn (x) (eq (k.get x) 1000)))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    let r = check(&mut c, &Scope::All, &exhaustive(Duration::from_secs(5))).unwrap();
    let r = by(&r, "offset-read");
    assert_eq!(r.status, Status::Passed, "{r:?}");
    assert!(r.evidence.is_some_and(Evidence::complete), "{r:?}");
}

/// A generate-via type inside another's representation: `Shelf` is built from a list of
/// `Bag`s, each built by `mk-bag`, and its counterexamples nest the calls.
#[test]
fn a_nested_generate_via_builds_inside_out() {
    let mut c = codebase();
    c.define(
        "(def mk-shelf (fn (bs) (Shelf bs)))
(def shelf-bags (fn (s) (match s ((Shelf bs) bs))))
(data Shelf (opaque) (generate-via mk-shelf) (Shelf (List Bag)))
(law shelves-hold-bags (fn (s) (>= (length (shelf-bags s)) 0)))
(law no-full-bag (fn (s) (match (shelf-bags s) ((Nil) true) ((Cons b _) (eq (length (bag-items b)) 0)))))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let r = check(
        &mut c,
        &Scope::Named("shelves-hold-bags".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Passed, "{:?}", r[0]);
    let r = check(
        &mut c,
        &Scope::Named("no-full-bag".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    assert_eq!(r[0].status, Status::Failed, "{:?}", r[0]);
    assert_eq!(
        r[0].counterexample.clone().unwrap(),
        ["(mk-shelf (Cons (mk-bag (Cons 0 (Nil))) (Nil)))"]
    );
}

/// A fault inside a generate-via function says which input it was building; the verdict is a
/// failure with the fault's own code.
#[test]
fn a_fault_building_an_input_names_the_input() {
    let mut c = cb("(def deep (fn (n) (if (< n 1) 0 (+ 1 (deep (- n 1))))))
(assume-total deep)
(def mk-deep (fn (n) (Deep (deep (+ 100 (abs n))))))
(data Deep (generate-via mk-deep) (Deep Int))
(law deep-ok (fn (d) (match d ((Deep n) (>= n 0)))))");
    let cfg = CheckConfig {
        trial: alang_interp::Config {
            max_depth: 40,
            ..trial()
        },
        ..CheckConfig::default()
    };
    let r = check(&mut c, &Scope::Named("deep-ok".into()), &cfg).unwrap();
    assert_eq!(r[0].status, Status::Failed, "{:?}", r[0]);
    let fault = r[0].fault.as_deref().unwrap();
    assert!(
        fault.starts_with("eval.stack_overflow: building input 1 with `mk-deep`: "),
        "{fault}"
    );
}

/// V5.1 item 2: a bag, a count kept beside the list, built only by `bag-of`.
const VIA_BAG: &str = "(def bag-of (fn (xs) (MkBag (length xs) xs)))
(def bag-size (fn (b) (match b ((MkBag n _) n))))
(def bag-items (fn (b) (match b ((MkBag _ xs) xs))))
(data Bag (opaque) (generate-via bag-of) (MkBag Int (List Int)))
(def ap (fn (f x) (f x)))";

/// V5.1 item 2: a property over an opaque input is proved over its generate-via's input.
#[test]
fn a_property_over_an_opaque_type_is_proved_through_generate_via() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{VIA_BAG}\n(law size-is-length (fn (b) (eq (bag-size b) (length (bag-items b)))))"
    ));
    let p = prove_one(&mut c, "size-is-length", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
}

/// V5.1 item 2: a generate-via outside the fragment declines the property with its own reason.
#[test]
fn a_generate_via_outside_the_fragment_names_itself() {
    let mut c = cb("(def tag-of (fn (s) (MkTag (string-length s))))
(def tag-n (fn (t) (match t ((MkTag n) n))))
(data Tag (opaque) (generate-via tag-of) (MkTag Int))
(law nonneg (fn (t) (>= (tag-n t) 0)))");
    assert_eq!(
        declined(&mut c, "nonneg").as_deref(),
        Some("uses String in tag-of")
    );
}

/// V5.1 item 2: a counterexample over the representation replays (and shows) as the
/// generate-via call.
#[test]
fn a_refutation_through_generate_via_shows_the_via_call() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{VIA_BAG}\n(law small (fn (b) (< (bag-size b) 2)))"
    ));
    // The attempt alone: its model replays as a failure only if it is wrapped in `bag-of`.
    let p = attempt_one(&mut c, "small", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    let rs = check(
        &mut c,
        &Scope::Named("small".into()),
        &CheckConfig {
            prove: Some(cfg()),
            ..CheckConfig::default()
        },
    )
    .unwrap();
    let r = rs.iter().find(|r| r.property == "small").unwrap();
    assert_eq!(r.status, Status::Failed, "{r:?}");
    assert!(
        r.counterexample.as_ref().unwrap()[0].starts_with("(bag-of "),
        "{r:?}"
    );
}

/// V5.1 item 2: a lambda or a `letrec` member capturing an opaque input sees the generate-via
/// applied to it (it is passed the representation, and applies the generate-via itself).
#[test]
fn a_captured_opaque_input_is_the_generate_via_call() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{VIA_BAG}
(law in-lambda (fn (b) (eq (ap (fn (n) (+ n (bag-size b))) 0) (length (bag-items b)))))
(law in-letrec (fn (b) (letrec ((go (fn (xs) (match xs ((Nil) (bag-size b)) ((Cons _ r) (go r))))))
  (eq (go (Nil)) (length (bag-items b))))))
(law lambda-small (fn (b) (< (ap (fn (n) (+ n (bag-size b))) 0) 2)))"
    ));
    for n in ["in-lambda", "in-letrec"] {
        let p = attempt_one(&mut c, n, cfg());
        assert_eq!(p.status, ProofStatus::Proved, "{n}: {p:?}");
    }
    let p = attempt_one(&mut c, "lambda-small", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
}

/// `Pos` through `pos-of`, which has a requires row and a prop. A generate-via is pure (no
/// division), so its rows are never assumed in its own body; but once its prop is proved, a
/// modular attempt abstracts it, and its calls must meet its rows.
fn via_pos(row: &str, prop: &str, law: &str) -> Codebase {
    cb(&format!(
        "(def pos-of (fn (n) (MkPos n)))
(spec pos-of : (-> Int Pos)
  (requires {row})
  (prop {prop}))
(def pos-n (fn (p) (match p ((MkPos k) k))))
(data Pos (opaque) (generate-via pos-of) (MkPos Int))
(law {law})"
    ))
}

/// V5.1 item 2 with item 3 (D3): applying a generate-via is a call like any other, so its
/// requires rows are checked there. Any representation, 0 included, is an input, so the row
/// may break, and the law, true only where it holds, is never proved.
#[test]
fn a_generate_via_whose_row_a_representation_breaks_refutes_the_law() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = via_pos(
        "pos (fn (n) (> n 0))",
        "positive (fn (n) (> (pos-n (pos-of n)) 0))",
        "positive (fn (p) (> (pos-n p) 0))",
    );
    let p = prove_one(&mut c, "pos-of/positive", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    // The modular program: `pos-of` abstracted, and the input's generate-via application is a
    // call site in the law's body, checked against `pos`.
    use alang_store::{Kind, MemberRef, PropInfo};
    struct S(MemberRef, PropInfo, MemberRef);
    impl mono::Specs for S {
        fn interface(&mut self, m: MemberRef) -> Option<Vec<PropInfo>> {
            (m == self.0).then(|| vec![self.1.clone()])
        }
        fn requires(&mut self, m: MemberRef) -> Vec<(String, MemberRef)> {
            if m == self.0 {
                vec![("pos".into(), self.2)]
            } else {
                Vec::new()
            }
        }
    }
    let props = c.props().unwrap();
    let axiom = props.iter().find(|p| p.name == "pos-of/positive").unwrap();
    let law = props.iter().find(|p| p.name == "positive").unwrap().clone();
    let pos_of = c.current_member(Kind::Term, "pos-of").unwrap().unwrap();
    let row = c.requires("pos-of").unwrap()[0].member;
    let mut s = S(pos_of, axiom.clone(), row);
    let cr = &mut c;
    let prog =
        alang_smt::on_stack(move || mono::property_with(&*cr, law.member, &law.name, None, &mut s))
            .unwrap();
    assert_eq!(prog.abstracted.len(), 1, "{prog:?}");
    assert!(
        prog.obligation_calls
            .iter()
            .any(|&s| prog.calls[s].callee == "pos-of" && prog.calls[s].fun.is_none()),
        "{:?}",
        prog.calls
    );
    let p = attempt_one(&mut c, "positive", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
}

/// V5.1 item 2 with item 3 (D3): a generate-via whose requires row every representation meets
/// is abstracted (the proof goes through its prop), its calls (the input's included) checked
/// against the row.
#[test]
fn a_generate_via_with_a_requires_every_input_meets_is_proved() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = via_pos(
        "any (fn (n) (if (> n 0) true (<= n 0)))",
        "back (fn (n) (eq (pos-n (pos-of n)) n))",
        "round (fn (p) (eq (pos-of (pos-n p)) p))",
    );
    let p = prove_one(&mut c, "pos-of/back", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    let p = attempt_one(&mut c, "round", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["pos-of"], "{p:?}");
}

/// V5.1 item 2: a proof through a generate-via rests on that function, which the type names
/// only by name: rebinding the name drops the proofs of what depends on the type, as it drops
/// their check results (A1.4).
#[test]
fn a_proof_through_generate_via_goes_when_the_generate_via_changes() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{VIA_BAG}\n(law size-is-length (fn (b) (eq (bag-size b) (length (bag-items b)))))"
    ));
    let p = prove_one(&mut c, "size-is-length", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    let checked = |c: &mut Codebase| {
        let r = check(
            c,
            &Scope::Named("size-is-length".into()),
            &CheckConfig::default(),
        )
        .unwrap();
        r.into_iter().next().unwrap()
    };
    // Still cached while nothing changed.
    let r = checked(&mut c);
    assert_eq!(r.proof.map(|p| p.status), Some(ProofStatus::Proved));
    // The law still holds of the new generate-via, but the proof was of the old one.
    c.update(
        "bag-of",
        "(def bag-of (fn (xs) (MkBag (length (append xs (Nil))) xs)))",
    )
    .unwrap_or_else(|d| panic!("{d:?}"));
    let r = checked(&mut c);
    assert_eq!(r.status, Status::Passed, "{r:?}");
    assert!(r.proof.is_none(), "{r:?}");
    // One under which it fails is never shown proved.
    c.update("bag-of", "(def bag-of (fn (xs) (MkBag 0 xs)))")
        .unwrap_or_else(|d| panic!("{d:?}"));
    let r = checked(&mut c);
    assert_eq!(r.status, Status::Failed, "{r:?}");
    assert!(r.proof.is_none(), "{r:?}");
}

/// `bag-size` with a spec prop over a `Bag` input (proved through `bag-of`), and `bad-bag`,
/// which builds a bag `bag-of` never would.
const VIA_SPEC: &str = "(def bag-of (fn (xs) (MkBag (length xs) xs)))
(def bag-size (fn (b) (match b ((MkBag n _) n))))
(def bag-items (fn (b) (match b ((MkBag _ xs) xs))))
(data Bag (opaque) (generate-via bag-of) (MkBag Int (List Int)))
(spec bag-size : (-> Bag Int)
  (prop counts (fn (b) (eq (bag-size b) (length (bag-items b))))))
(def bad-bag (fn (n) (MkBag 5 (Nil))))";

/// V5.1 item 2: a prop proved through a generate-via holds only of the values it builds, so it
/// is never an axiom about every `Bag`: a law about a bag built otherwise is refuted.
#[test]
fn a_prop_proved_through_generate_via_is_no_axiom() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{VIA_SPEC}
(law bad (fn (n) (eq (bag-size (bad-bag n)) (length (bag-items (bad-bag n))))))"
    ));
    let p = prove_one(&mut c, "bag-size/counts", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    let p = attempt_one(&mut c, "bad", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
}

/// V5.1 item 2: a callee's prop over an opaque input stays out of its interface, so its plain
/// props still abstract it, and a caller is still proved modularly.
#[test]
fn an_opaque_input_prop_leaves_the_interface_usable() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{VIA_BAG}
(def pick (fn (n) (if (< n 0) 0 n)))
(spec pick : (-> Int Int)
  (prop nonneg (fn (n) (>= (pick n) 0)))
  (prop bag (fn (b) (>= (pick (bag-size b)) 0))))
(law twice (fn (n) (>= (pick (pick n)) 0)))"
    ));
    for n in ["pick/nonneg", "pick/bag"] {
        let p = prove_one(&mut c, n, cfg());
        assert_eq!(p.status, ProofStatus::Proved, "{n}: {p:?}");
    }
    let p = attempt_one(&mut c, "twice", cfg());
    assert_eq!(p.status, ProofStatus::Proved, "{p:?}");
    assert_eq!(p.callees, ["pick"], "{p:?}");
}

/// V5.1 item 2: `Program::vias` keeps step with the inputs: an opaque input after an Int one
/// replays as the generate-via call in its own position.
#[test]
fn an_opaque_input_after_another_replays_in_place() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{VIA_BAG}\n(law mixed (fn (n b) (< (+ n (bag-size b)) 100)))"
    ));
    let p = attempt_one(&mut c, "mixed", cfg());
    assert_eq!(p.status, ProofStatus::Refuted, "{p:?}");
    let rs = check(
        &mut c,
        &Scope::Named("mixed".into()),
        &CheckConfig {
            prove: Some(cfg()),
            ..CheckConfig::default()
        },
    )
    .unwrap();
    let r = rs.iter().find(|r| r.property == "mixed").unwrap();
    assert_eq!(r.status, Status::Failed, "{r:?}");
    let cx = r.counterexample.as_ref().unwrap();
    assert!(!cx[0].starts_with('('), "{r:?}");
    assert!(cx[1].starts_with("(bag-of "), "{r:?}");
}
