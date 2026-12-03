use std::time::Duration;

use alang_check::adequacy::{Adequacy, AdequacyConfig, adequacy};
use alang_check::mutate::mutants;
use alang_check::{CheckConfig, Scope, check};
use alang_store::Codebase;
use alang_syntax::{TopLevel, parse_program};

const SORT: &str = "(data (List a) (Nil) (Cons a (List a)))
(def insert (fn (x xs) (match xs ((Nil) (Cons x (Nil))) ((Cons y r) (if (<= x y) (Cons x xs) (Cons y (insert x r)))))))
(def sort (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (sort r))))))
(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (<= x y) (sorted? r) false)))))))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))";

const SORTED: &str = "(prop sorted (fn (xs) (sorted? (sort xs))))";
const KEEPS: &str = "(prop keeps (fn (xs) (eq (length (sort xs)) (length xs))))";

fn cb(extra: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!("{SORT}\n{extra}")).unwrap();
    c
}

fn weak() -> String {
    format!("(spec sort : (-> (List Int) (List Int)) {SORTED})")
}

fn strong() -> String {
    format!("(spec sort : (-> (List Int) (List Int)) {SORTED} {KEEPS})")
}

/// How many mutants `name`'s stored definition has.
fn mutant_count(c: &Codebase, name: &str) -> u32 {
    let src = c
        .stored_source(alang_store::Kind::Term, name)
        .unwrap()
        .unwrap();
    let forms = parse_program(&src);
    let Ok([TopLevel::Def(d)]) = forms.as_deref() else {
        panic!("not one definition: {src}");
    };
    mutants(&c.env().unwrap(), d).len() as u32
}

/// Every generated mutant is accounted for exactly once.
fn accounted(c: &Codebase, a: &Adequacy) {
    assert_eq!(
        a.run + a.dropped + a.unrun + a.capped,
        mutant_count(c, &a.subject),
        "{a:#?}"
    );
    assert_eq!(
        a.killed as usize + a.survived.len(),
        a.run as usize,
        "{a:#?}"
    );
    assert_eq!(a.warning.is_some(), a.run == 0, "{a:#?}");
    assert!(a.unapplied + a.stuck_in_todo <= a.dropped, "{a:#?}");
    assert_eq!(a.killed_mutants.len(), a.killed as usize, "{a:#?}");
    for k in &a.killed_mutants {
        assert!(
            !a.survived
                .iter()
                .any(|s| s.path == k.path && s.diff == k.diff),
            "{k:?} both killed and survived: {a:#?}"
        );
    }
}

/// Runs over one subject are combined by mutant identity (the std gate), so a result names the
/// mutants it killed, not just how many: a mutant a run dropped is in neither list.
#[test]
fn killed_mutants_are_named() {
    let mut c = cb(&weak());
    let weak_run = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    accounted(&c, &weak_run);
    let s = &weak_run.survived[0];
    let mut c = cb(&strong());
    let strong_run = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    accounted(&c, &strong_run);
    assert!(strong_run.survived.is_empty(), "{strong_run:#?}");
    // The weak spec's survivor is among the strong spec's kills, under the same identity.
    assert!(
        strong_run
            .killed_mutants
            .iter()
            .any(|k| k.path == s.path && k.diff == s.diff),
        "{strong_run:#?}"
    );
}

#[test]
fn a_weak_spec_lets_a_mutant_survive() {
    let mut c = cb(&weak());
    let before = c.view("sort").unwrap();
    let a = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    assert_eq!(a.subject, "sort");
    assert_eq!(a.unrun, 0);
    assert_eq!(a.capped, 0);
    assert_eq!(a.run, 2, "{a:#?}");
    assert_eq!(a.killed, 1, "{a:#?}");
    assert_eq!(a.survived.len(), 1);
    let s = &a.survived[0];
    assert_eq!(s.operator, "arm.body");
    assert_eq!(s.path, "sort/body/fn-body");
    assert!(
        s.mutant_source.contains("((Cons x r) (Nil))"),
        "{}",
        s.mutant_source
    );
    assert!(s.diff.starts_with("- (match xs"), "{}", s.diff);
    // The image is untouched.
    assert_eq!(c.view("sort").unwrap(), before);
}

#[test]
fn an_unrelated_dependent_does_not_hide_a_survivor() {
    let mut c = cb(&format!(
        "(def size (fn (xs) (+ 1 (length (sort xs)))))\n{}",
        weak()
    ));
    let a = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    assert_eq!((a.killed, a.run), (1, 2), "{a:#?}");
    assert_eq!(a.survived.len(), 1, "{a:#?}");
    assert!(
        a.survived[0].mutant_source.contains("((Cons x r) (Nil))"),
        "{a:#?}"
    );
}

#[test]
fn a_strong_spec_kills_every_mutant() {
    let mut c = cb(&strong());
    let a = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    assert_eq!((a.killed, a.run), (2, 2), "{a:#?}");
    assert!(a.survived.is_empty());
}

#[test]
fn laws_need_a_target_they_depend_on() {
    let mut c = cb("(law sort-sorted (fn (xs) (sorted? (sort xs))))");
    let cfg = AdequacyConfig::default();
    assert_eq!(
        adequacy(&mut c, "sort-sorted", None, &cfg)
            .unwrap_err()
            .code,
        "check.no_target"
    );
    assert_eq!(
        adequacy(&mut c, "sort-sorted", Some("length"), &cfg)
            .unwrap_err()
            .code,
        "check.no_target"
    );
    let a = adequacy(&mut c, "sort-sorted", Some("sort"), &cfg).unwrap();
    accounted(&c, &a);
    assert_eq!((a.killed, a.run, a.survived.len()), (1, 2, 1), "{a:#?}");
}

#[test]
fn a_law_target_that_is_not_a_term_has_no_target() {
    let mut c = cb("(law sort-sorted (fn (xs) (sorted? (sort xs))))");
    let cfg = AdequacyConfig::default();
    for t in ["nope", "List", "sort-sorted"] {
        let e = adequacy(&mut c, "sort-sorted", Some(t), &cfg).unwrap_err();
        assert_eq!(e.code, "check.no_target", "{t}: {e:?}");
    }
}

#[test]
fn a_spec_without_an_implementation_has_no_subject() {
    let mut c = cb("(spec later : (-> Int Int) (prop p (fn (x) (eq (later x) x))))");
    assert_eq!(
        adequacy(&mut c, "later", None, &AdequacyConfig::default())
            .unwrap_err()
            .code,
        "check.no_target"
    );
}

#[test]
fn a_law_that_needs_work_is_refused() {
    let mut c = cb("(law sort-sorted (fn (xs) (sorted? (sort xs))))");
    // `sorted?` now returns an Int, so the law no longer checks and goes to todo.
    let u = c.update("sorted?", "(def sorted? (fn (xs) 0))").unwrap();
    assert!(
        u.todo.iter().any(|t| t.name == "sort-sorted"),
        "{:?}",
        u.todo
    );
    let e = adequacy(
        &mut c,
        "sort-sorted",
        Some("sort"),
        &AdequacyConfig::default(),
    )
    .unwrap_err();
    assert_eq!(e.code, "check.needs_work", "{e:?}");
}

#[test]
fn a_spec_row_that_needs_work_is_refused() {
    let mut c = cb(&weak());
    // `sorted?` now returns an Int, so the `sorted` property no longer checks.
    let u = c.update("sorted?", "(def sorted? (fn (xs) 0))").unwrap();
    assert!(
        u.todo.iter().any(|t| t.name == "sort/sorted"),
        "{:?}",
        u.todo
    );
    let e = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap_err();
    assert_eq!(e.code, "check.needs_work", "{e:?}");
}

#[test]
fn a_spec_that_already_fails_is_refused() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def inc (fn (x) (+ x 5)))
(spec inc : (-> Int Int) (prop one (fn (x) (eq (inc x) (+ x 1)))))",
    )
    .unwrap();
    // Every mutant would "fail" the property, so without a baseline the score is 100%.
    let e = adequacy(&mut c, "inc", None, &AdequacyConfig::default()).unwrap_err();
    assert_eq!(e.code, "check.needs_work", "{e:?}");
    assert!(e.message.contains("inc/one"), "{e:?}");
    assert!(
        e.hint
            .as_deref()
            .is_some_and(|h| h.contains("doesn't pass on the current implementation")),
        "{e:?}"
    );
}

#[test]
fn a_baseline_out_of_time_is_refused() {
    // Nothing is cached yet, so with no time the baseline itself goes unchecked.
    let mut c = cb(&weak());
    let cfg = AdequacyConfig {
        time: Duration::ZERO,
        ..AdequacyConfig::default()
    };
    let e = adequacy(&mut c, "sort", None, &cfg).unwrap_err();
    assert_eq!(e.code, "check.needs_work", "{e:?}");
}

#[test]
fn results_are_cached() {
    let mut c = cb(&weak());
    let first = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    // With no time, a fresh run leaves every mutant unrun: only the cache can produce this.
    let cfg = AdequacyConfig {
        time: Duration::ZERO,
        ..AdequacyConfig::default()
    };
    assert_eq!(adequacy(&mut c, "sort", None, &cfg).unwrap(), first);
}

#[test]
fn a_different_mutant_cap_misses_the_cache() {
    let mut c = cb(&weak());
    let first = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    let cfg = AdequacyConfig {
        max_mutants: 0,
        ..AdequacyConfig::default()
    };
    let a = adequacy(&mut c, "sort", None, &cfg).unwrap();
    accounted(&c, &a);
    assert_eq!(
        (a.run, a.killed, a.unrun, a.dropped),
        (0, 0, 0, 0),
        "{a:#?}"
    );
    assert_eq!(a.capped, mutant_count(&c, "sort"));
    // Each config keeps its own record.
    let again = AdequacyConfig {
        time: Duration::ZERO,
        ..AdequacyConfig::default()
    };
    assert_eq!(adequacy(&mut c, "sort", None, &again).unwrap(), first);
}

#[test]
fn the_cap_reports_what_it_left_out() {
    let mut c = cb(&strong());
    let n = mutant_count(&c, "sort");
    assert!(n > 1, "{n}");
    let cfg = AdequacyConfig {
        max_mutants: 1,
        ..AdequacyConfig::default()
    };
    let a = adequacy(&mut c, "sort", None, &cfg).unwrap();
    accounted(&c, &a);
    assert_eq!(a.capped, n - 1, "{a:#?}");
}

#[test]
fn out_of_time_mutants_are_unrun_and_not_cached() {
    let mut c = cb(&weak());
    // The baseline check is cached, so it passes even with no time left.
    check(
        &mut c,
        &Scope::Named("sort".into()),
        &CheckConfig::default(),
    )
    .unwrap();
    let cfg = AdequacyConfig {
        time: Duration::ZERO,
        ..AdequacyConfig::default()
    };
    let a = adequacy(&mut c, "sort", None, &cfg).unwrap();
    accounted(&c, &a);
    assert_eq!(
        (a.run, a.killed, a.capped, a.dropped),
        (0, 0, 0, 0),
        "{a:#?}"
    );
    assert_eq!(a.unrun, mutant_count(&c, "sort"));
    // An incomplete result is never reused.
    let full = adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    accounted(&c, &full);
    assert_eq!((full.run, full.unrun), (2, 0), "{full:#?}");
}

/// V1 (locks, adequacy, drift) on namespaced names: everything is stored and reported in full,
/// and directives in a resubmission don't make it a change.
#[test]
fn locks_adequacy_and_drift_work_in_a_namespace() {
    use alang_store::{Kind, LockState};
    let geo_spec = format!("(namespace geo)\n(spec sort : (-> (List Int) (List Int)) {SORTED})");
    let geo_law = "(namespace geo)\n(law sort-keeps (fn (xs) (eq (length (sort xs)) (length xs))))";
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!("(namespace geo)\n{SORT}")).unwrap();
    c.define(&geo_spec).unwrap();
    c.define(geo_law).unwrap();
    c.lock("geo.sort").unwrap();
    c.lock("geo.sort-keeps").unwrap();
    let names: Vec<String> = c.locks().unwrap().into_iter().map(|l| l.name).collect();
    assert_eq!(names, ["geo.sort/sorted", "geo.sort-keeps"]);

    // Adequacy mutates the stored (fully qualified) definition, as at the root.
    let cfg = AdequacyConfig::default();
    let a = adequacy(&mut c, "geo.sort", None, &cfg).unwrap();
    accounted(&c, &a);
    assert_eq!(a.subject, "geo.sort");
    assert_eq!((a.killed, a.run, a.survived.len()), (1, 2, 1), "{a:#?}");
    assert!(a.warning.is_none(), "{a:#?}");
    assert!(
        a.survived[0]
            .mutant_source
            .contains("((geo.Cons x r) (geo.Nil))"),
        "{a:#?}"
    );
    // A law's target, with a namespaced constructor to drop to a nullary one.
    let a = adequacy(&mut c, "geo.sort-keeps", Some("geo.insert"), &cfg).unwrap();
    accounted(&c, &a);
    assert_eq!(a.subject, "geo.insert");
    assert!(a.run > 0 && a.warning.is_none(), "{a:#?}");
    let src = c.stored_source(Kind::Term, "geo.insert").unwrap().unwrap();
    let forms = parse_program(&src);
    let Ok([TopLevel::Def(d)]) = forms.as_deref() else {
        panic!("{src}");
    };
    let ms = mutants(&c.env().unwrap(), d);
    assert!(
        ms.iter()
            .any(|m| m.operator == "ctor.nullary" && m.to == "(geo.Nil)"),
        "{ms:#?}"
    );

    // The locked rows resubmitted under a header with short names, or in full with no
    // directive, are unchanged; a real change is still refused.
    c.update("geo.sort", &geo_spec).unwrap();
    c.update(
        "geo.sort",
        "(spec geo.sort : (-> (geo.List Int) (geo.List Int)) (prop sorted (fn (xs) (geo.sorted? (geo.sort xs)))))",
    )
    .unwrap();
    c.update("geo.sort-keeps", geo_law).unwrap();
    assert_eq!(
        c.update(
            "geo.sort",
            "(namespace geo)\n(spec sort : (-> (List Int) (List Int)) (prop sorted (fn (xs) true)))"
        )
        .unwrap_err()[0]
            .code,
        "spec.locked"
    );
    assert_eq!(
        c.lock_state(Kind::Spec, "geo.sort/sorted").unwrap(),
        Some(LockState::Locked)
    );

    // A helper changes: the locked row drifts, and the moved helper is named in full.
    c.update(
        "geo.sorted?",
        "(namespace geo)\n(def sorted? (fn (xs) (match xs ((Nil) true) ((Cons x r) (match r ((Nil) true) ((Cons y _) (if (> x y) false (sorted? r))))))))",
    )
    .unwrap();
    let v = c.lock_view(Kind::Spec, "geo.sort/sorted").unwrap().unwrap();
    assert_eq!(v.state, LockState::Drifted);
    assert_eq!(v.moved_helpers, ["geo.sorted?"]);
    let law = c.lock_view(Kind::Law, "geo.sort-keeps").unwrap().unwrap();
    assert_eq!(law.state, LockState::Locked);

    // A locked law isn't renamed, nor a definition with locked properties, so either keeps
    // the whole namespace put.
    let ds = c.rename_namespace("geo", "shapes").unwrap_err();
    assert!(ds.iter().all(|d| d.code == "spec.locked"), "{ds:?}");
    assert!(
        ds.iter().any(|d| d.message.contains("geo.sort-keeps")),
        "{ds:?}"
    );
    assert!(
        ds.iter().any(|d| d.message.contains("geo.sort/sorted")),
        "{ds:?}"
    );
    assert!(c.view("geo.sort").is_ok());
    assert_eq!(
        c.rename(Kind::Law, "geo.sort-keeps", "geo.keeps")
            .unwrap_err()[0]
            .code,
        "spec.locked"
    );
    // Once a human unlocks both, the namespace moves.
    c.unlock("geo.sort-keeps").unwrap();
    assert_eq!(
        c.rename_namespace("geo", "shapes").unwrap_err()[0].code,
        "spec.locked"
    );
    c.unlock("geo.sort").unwrap();
    c.rename_namespace("geo", "shapes").unwrap();
    assert!(c.view("shapes.sort").is_ok());
    assert!(c.locks().unwrap().is_empty());
}

/// A mutant of an `(assume-total …)`ed definition carries the claim: re-affirming it is what
/// lets the mutant keep the spec's pure type, so its mutants run instead of all being dropped
/// as not fitting (and one that really diverges is killed by the step budget).
#[test]
fn mutants_of_an_assumed_definition_carry_the_assumption() {
    let mut c = cb("(spec range : (-> Int Int (! [] (List Int)))
  (prop len (fn (xs) (eq (length (range 0 (length xs))) (length xs))))
  (prop empty (fn (n) (eq (range n n) (Nil))))
  (prop head (fn (xs) (eq (range 5 (+ 6 (length xs))) (Cons 5 (range 6 (+ 6 (length xs))))))))
(def range (fn (lo hi) (if (>= lo hi) (Nil) (Cons lo (range (+ lo 1) hi)))))
(assume-total range)");
    let before = c.assumptions().unwrap();
    let a = adequacy(&mut c, "range", None, &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    // Every mutant that still type-checks runs: only the equivalent ones are dropped.
    assert!(a.run >= 10, "{a:#?}");
    assert_eq!(a.killed, a.run, "{a:#?}");
    // The image is untouched: the claim is still about the original.
    assert_eq!(c.assumptions().unwrap(), before);
}

/// Whether the subject is assumed total changes which mutants fit (they carry the claim), so a
/// result cached without the claim is not served once it is made.
#[test]
fn an_assumption_misses_the_cache() {
    let mut c = cb(&strong());
    adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    c.define("(assume-total sort)").unwrap();
    let cfg = AdequacyConfig {
        time: Duration::ZERO,
        ..AdequacyConfig::default()
    };
    let a = adequacy(&mut c, "sort", None, &cfg).unwrap();
    assert!(a.unrun > 0, "served from the cache: {a:#?}");
}

/// A law that reaches its target only through a caller does not see a mutant that breaks that
/// caller (the caller keeps its old version and goes to `todo`): such a mutant is dropped, not
/// reported as a survivor.
#[test]
fn a_mutant_that_breaks_the_laws_path_does_not_survive() {
    let mut c = cb("(def tag (fn (c n) (Pair c (+ n 1))))
(def bump (fn (x) (match (tag #\\a x) ((Pair _ m) m))))
(law bump-adds (fn (x) (eq (bump x) (+ x 1))))");
    let a = adequacy(&mut c, "bump-adds", Some("tag"), &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    // (+ c 1) makes c an Int, which bump's (tag #\a x) cannot pass: bump breaks, so the law
    // would still run the original tag.
    assert!(
        a.survived
            .iter()
            .all(|s| !s.mutant_source.contains("(+ c 1)")),
        "{a:#?}"
    );
    // That mutant applied, but left bump in todo: counted apart from the other drops.
    assert!(a.stuck_in_todo >= 1, "{a:#?}");
    // (Pair n (+ n 1)) fits bump and differs only where the law does not look: a survivor.
    assert_eq!(a.survived.len(), 1, "{a:#?}");
    assert!(
        a.survived[0].mutant_source.contains("(Pair n (+ n 1))"),
        "{a:#?}"
    );
}

/// A law's target with a spec of its own: a mutant that no longer conforms to that spec (here a
/// narrower type) is dropped from the law's run, as it is from the spec's, so the two runs score
/// the same mutants and can be combined.
#[test]
fn a_law_drops_mutants_that_break_its_targets_spec() {
    const SRC: &str = "(def first (fn (x y) x))
(law same (fn (x) (eq (first x x) x)))";
    // Without a spec, (fn (x y) y) fits and the law cannot tell it apart.
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(SRC).unwrap();
    let a = adequacy(&mut c, "same", Some("first"), &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    assert!(a.survived.iter().any(|s| s.diff == "- x\n+ y"), "{a:#?}");
    // With one at (forall (a b) (-> a b a)), that mutant's type (-> a b b) does not conform.
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&format!(
        "{SRC}\n(spec first : (forall (a b) (-> a b (! [] a))) (prop p (fn (x y) (eq (first x y) x))))"
    ))
    .unwrap();
    let a = adequacy(&mut c, "same", Some("first"), &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    assert!(!a.survived.iter().any(|s| s.diff == "- x\n+ y"), "{a:#?}");
    assert!(a.dropped >= 1, "{a:#?}");
}

/// With tag annotated, a mutant that changes its type is refused by `update` itself: it is
/// counted as unapplied, not as stuck in todo.
#[test]
fn mutants_update_refuses_are_counted_as_unapplied() {
    let mut c = cb(
        "(def tag : (-> Char Int (Pair Char Int)) (fn (c n) (Pair c (+ n 1))))
(def bump (fn (x) (match (tag #\\a x) ((Pair _ m) m))))
(law bump-adds (fn (x) (eq (bump x) (+ x 1))))",
    );
    let a = adequacy(&mut c, "bump-adds", Some("tag"), &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    assert!(a.unapplied >= 1, "{a:#?}");
    assert_eq!(a.stuck_in_todo, 0, "{a:#?}");
    // The annotation also rules out (Pair n (+ n 1)), the unannotated run's survivor.
    assert!(a.survived.is_empty(), "{a:#?}");
}

/// An assumed helper whose caller is annotated without div (std's int.pow and pow-up): each
/// mutant of the helper carries the re-affirmed claim, so the caller leaves todo and the law
/// runs the mutant instead of dropping it as stuck.
#[test]
fn mutants_of_an_assumed_helper_reach_an_annotated_caller() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def down (fn (n acc) (if (<= n 0) acc (down (- n 1) (+ acc 2)))))
(assume-total down)
(def twice : (-> Int (! [] Int)) (fn (n) (down n 0)))
(law twice-doubles (fn (n) (if (< n 0) true (if (< n 50) (eq (twice n) (* 2 n)) true))))",
    )
    .unwrap();
    let a = adequacy(
        &mut c,
        "twice-doubles",
        Some("down"),
        &AdequacyConfig::default(),
    )
    .unwrap();
    accounted(&c, &a);
    assert_eq!(a.stuck_in_todo, 0, "{a:#?}");
    assert!(a.run >= 1, "{a:#?}");
}

/// A helper of an assumed definition, behind a caller annotated without div (std's http
/// parser: helpers of `step`, under the assumed `run`, under `parse-response`). A mutant of the
/// helper moves the assumed definition and makes its claim stale; re-affirmed in the mutant's
/// scratch, the caller keeps its pure type and the law runs the mutant.
#[test]
fn mutants_of_a_helper_under_an_assumed_definition_run() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def bump (fn (acc) (+ acc 2)))
(def loop (fn (n acc) (if (<= n 0) acc (loop (- n 1) (bump acc)))))
(assume-total loop)
(def twice : (-> Int (! [] Int)) (fn (n) (loop n 0)))
(law twice-doubles (fn (n) (if (< n 0) true (if (< n 50) (eq (twice n) (* 2 n)) true))))",
    )
    .unwrap();
    let a = adequacy(
        &mut c,
        "twice-doubles",
        Some("bump"),
        &AdequacyConfig::default(),
    )
    .unwrap();
    accounted(&c, &a);
    assert_eq!(a.stuck_in_todo, 0, "{a:#?}");
    assert!(a.run >= 1 && a.warning.is_none(), "{a:#?}");
    // The claim stays as it was outside the scratch.
    assert!(c.assumptions().unwrap().iter().all(|x| !x.stale));
}

/// A claim that was already stale is not brought back by a mutant.
#[test]
fn a_stale_assumption_is_not_reaffirmed_for_a_mutant() {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(
        "(def bump (fn (acc) (+ acc 2)))
(def loop (fn (n acc) (if (<= n 0) acc (loop (- n 1) (bump acc)))))
(assume-total loop)
(def twice (fn (n) (loop n 0)))
(law twice-doubles (fn (n) (if (< n 0) true (if (< n 50) (eq (twice n) (* 2 n)) true))))",
    )
    .unwrap();
    c.update(
        "loop",
        "(def loop (fn (n acc) (if (< n 1) acc (loop (- n 1) (bump acc)))))",
    )
    .unwrap();
    assert!(c.assumptions().unwrap()[0].stale);
    adequacy(
        &mut c,
        "twice-doubles",
        Some("bump"),
        &AdequacyConfig::default(),
    )
    .unwrap();
    assert!(c.assumptions().unwrap()[0].stale);
    let twice = c
        .ls("twice")
        .unwrap()
        .into_iter()
        .find(|i| i.name == "twice")
        .unwrap();
    assert!(twice.type_text.contains("div"), "{}", twice.type_text);
}

/// The `adequacy.no_mutants_ran` warning says why no mutant ran and where they went.
#[test]
fn the_no_mutants_ran_warning_gives_the_counts() {
    use alang_check::adequacy::no_mutants_ran;
    let a = Adequacy {
        name: "l".into(),
        subject: "f".into(),
        killed: 0,
        killed_mutants: Vec::new(),
        run: 0,
        survived: Vec::new(),
        unrun: 1,
        capped: 2,
        dropped: 7,
        unapplied: 4,
        stuck_in_todo: 3,
        warning: Some("no mutant of `f` fit, so the score says nothing about the spec".into()),
    };
    assert_eq!(
        no_mutants_ran(&a).unwrap(),
        "no mutant of `f` fit, so the score says nothing about the spec (10 generated: 7 dropped, \
         of which 4 did not apply and 3 stayed in todo; 1 not run; 2 capped)"
    );
    let none = Adequacy {
        run: 0,
        dropped: 0,
        unrun: 0,
        capped: 0,
        unapplied: 0,
        stuck_in_todo: 0,
        warning: Some("`f` has nothing to mutate, so the score says nothing".into()),
        ..a.clone()
    };
    assert_eq!(
        no_mutants_ran(&none).unwrap(),
        "`f` has nothing to mutate, so the score says nothing"
    );
    let ran = Adequacy {
        run: 1,
        warning: None,
        ..a
    };
    assert_eq!(no_mutants_ran(&ran), None);
}

/// A claim added on a definition outside the spec's path changes neither the properties nor
/// the subject, but mutants re-affirm every claim in force, so the cached result is not reused.
#[test]
fn a_new_claim_on_a_caller_misses_the_cache() {
    let mut c = cb(&format!(
        "{}\n(def sort-twice (fn (xs) (sort (sort xs))))",
        strong()
    ));
    adequacy(&mut c, "sort", None, &AdequacyConfig::default()).unwrap();
    let cfg = AdequacyConfig {
        time: Duration::ZERO,
        ..AdequacyConfig::default()
    };
    assert_eq!(
        adequacy(&mut c, "sort", None, &cfg).unwrap().unrun,
        0,
        "cached"
    );
    let props = c.props().unwrap();
    c.define("(assume-total sort-twice)").unwrap();
    assert_eq!(c.props().unwrap(), props, "the spec did not move");
    let a = adequacy(&mut c, "sort", None, &cfg).unwrap();
    assert!(a.unrun > 0, "served from the cache: {a:#?}");
}

/// A subject with a letrec (LR1): its stored source is mutated inside the member, each mutant
/// printed and applied with `update`, and a spec that pins the sum kills what it runs.
#[test]
fn a_letrec_subject_is_mutated_inside_its_members() {
    let mut c = cb("(def total (fn (xs) (letrec ((go (fn (ys acc) (match ys ((Nil) acc) ((Cons y r) (go r (+ acc y))))))) (go xs 0))))
(spec total : (-> (List Int) Int)
  (prop one (fn (x) (eq (total (Cons x (Nil))) x)))
  (prop cons (fn (x xs) (eq (total (Cons x xs)) (+ x (total xs))))))");
    let a = adequacy(&mut c, "total", None, &AdequacyConfig::default()).unwrap();
    accounted(&c, &a);
    assert!(a.warning.is_none(), "{a:#?}");
    // Mutants inside the member ran (applied through `update`) and were killed.
    assert!(
        a.killed_mutants
            .iter()
            .any(|k| k.path.starts_with("total/body/fn-body/bind[0]/fn-body/")),
        "{a:#?}"
    );
    assert!(a.survived.is_empty(), "{a:#?}");
}
