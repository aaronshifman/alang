//! Call-site precondition checks (V6 A11, A12): under `prove`, every call in a checked
//! implementation's own body to a callee with `requires` rows is asked of the solver, each
//! `sat` model replayed in the interpreter, and the results cached by caller and requires.

mod common;

use std::time::Duration;

use alang_check::prove::ProveConfig;
use alang_check::{CheckConfig, CheckResult, Scope};
use alang_store::Codebase;
use common::{cb, cfg};

const LIB: &str = "(def pred (fn (n) (- n 1)))
(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))) (prop smaller (fn (n) (< (pred n) n))))";

const BACK: &str = "(def back (fn (n) (pred n)))
(spec back : (-> Int Int) (prop any (fn (n) (eq (back n) (back n)))))";

fn check_with(c: &mut Codebase, n: &str, prove: Option<ProveConfig>) -> Vec<CheckResult> {
    let cfg = CheckConfig {
        time: Duration::from_secs(120),
        prove,
        ..Default::default()
    };
    alang_check::check(c, &Scope::Named(n.into()), &cfg).unwrap()
}

fn prove_all(c: &mut Codebase, n: &str) -> Vec<CheckResult> {
    check_with(c, n, Some(cfg()))
}

/// A solver that never answers, with a short per-query budget.
fn slow() -> ProveConfig {
    ProveConfig {
        solver: Some(alang_smt::test_slow_solver()),
        time: Duration::from_millis(300),
        ..cfg()
    }
}

fn warnings(rs: &[CheckResult], code: &str) -> Vec<String> {
    rs.iter()
        .flat_map(|r| &r.warnings)
        .filter(|w| w.code == code)
        .map(|w| w.message.clone())
        .collect()
}

#[test]
fn a_violating_call_is_warned_with_a_replayed_model() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    let rs = prove_all(&mut c, "back");
    let ws = warnings(&rs, "spec.precondition");
    assert_eq!(ws.len(), 1, "{rs:?}");
    assert!(
        ws[0].contains("`back` calls `pred`") && ws[0].contains("pred/pos"),
        "{}",
        ws[0]
    );
    assert!(ws[0].contains(" at back/body/"), "{}", ws[0]);
    // The model's argument, replayed: an Int the row rejects (≤ 0).
    let arg = ws[0]
        .split(" with (")
        .nth(1)
        .and_then(|s| s.split(')').next())
        .unwrap_or_else(|| panic!("no argument values: {}", ws[0]));
    let n: i64 = arg
        .parse()
        .unwrap_or_else(|_| panic!("not an Int: {arg} in {}", ws[0]));
    assert!(n <= 0, "{}", ws[0]);
    assert!(warnings(&rs, "check.smt_mismatch").is_empty(), "{rs:?}");
    // It is a warning on the caller's result, never an error: the result still passes.
    let r = rs.iter().find(|r| r.property == "back/any").unwrap();
    assert_eq!(r.status, alang_check::Status::Passed, "{r:?}");
    assert!(r.warnings.iter().any(|w| w.code == "spec.precondition"));
}

#[test]
fn every_argument_is_shown() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb("(def sub (fn (a b) (- a b)))
(spec sub : (-> Int Int Int) (requires ordered (fn (a b) (>= a b))))
(def go (fn (n) (sub 3 (+ n 5))))
(spec go : (-> Int Int) (prop any (fn (n) (eq (go n) (go n)))))");
    let rs = prove_all(&mut c, "go");
    let ws = warnings(&rs, "spec.precondition");
    assert_eq!(ws.len(), 1, "{rs:?}");
    assert!(ws[0].contains("`go` calls `sub`"), "{}", ws[0]);
    assert!(ws[0].contains("with (3, "), "{}", ws[0]);
    assert!(ws[0].ends_with("which `sub/ordered` rejects"), "{}", ws[0]);
}

#[test]
fn a_call_guarded_by_if_gets_no_warning() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{LIB}
(def safe (fn (n) (if (> n 0) (pred n) 0)))
(spec safe : (-> Int Int) (prop any (fn (n) (eq (safe n) (safe n)))))"
    ));
    let rs = prove_all(&mut c, "safe");
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
    assert!(warnings(&rs, "check.smt_mismatch").is_empty(), "{rs:?}");
    // Every query was unsat: the result is cached.
    assert_eq!(c.cache_rows().unwrap().preconditions.len(), 1);
}

#[test]
fn a_call_guarded_by_match_gets_no_warning() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{LIB}
(def first-pred (fn (xs) (match xs ((Nil) 0) ((Cons x _) (if (> x 0) (pred x) 0)))))
(spec first-pred : (-> (List Int) Int) (prop any (fn (xs) (eq (first-pred xs) (first-pred xs)))))
(def head-pred (fn (xs) (match xs ((Nil) 0) ((Cons x _) (pred x)))))
(spec head-pred : (-> (List Int) Int) (prop any (fn (xs) (eq (head-pred xs) (head-pred xs)))))"
    ));
    assert!(warnings(&prove_all(&mut c, "first-pred"), "spec.precondition").is_empty());
    let rs = prove_all(&mut c, "head-pred");
    let ws = warnings(&rs, "spec.precondition");
    assert_eq!(ws.len(), 1, "{rs:?}");
    assert!(ws[0].contains("`head-pred` calls `pred`"), "{}", ws[0]);
}

#[test]
fn undecided_queries_give_no_warning() {
    // A solver that never answers: no warning, nothing cached.
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    let cfg = CheckConfig {
        time: Duration::from_secs(30),
        prove: Some(slow()),
        ..Default::default()
    };
    let rs = alang_check::check(&mut c, &Scope::Named("back".into()), &cfg).unwrap();
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
    assert!(warnings(&rs, "check.smt_mismatch").is_empty(), "{rs:?}");
    assert!(c.cache_rows().unwrap().preconditions.is_empty());
}

#[test]
fn results_are_cached_by_caller_and_requires() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    let first = warnings(&prove_all(&mut c, "back"), "spec.precondition");
    assert_eq!(first.len(), 1);
    let rows = c.cache_rows().unwrap().preconditions;
    assert_eq!(rows.len(), 1, "{rows:?}");
    let back = c
        .current_member(alang_store::Kind::Term, "back")
        .unwrap()
        .unwrap();
    assert_eq!(rows[0].caller, back);
    // The second run's solver never answers: the warning can only come from the cache.
    let again = warnings(
        &check_with(&mut c, "back", Some(slow())),
        "spec.precondition",
    );
    assert_eq!(again, first);
    // A new requires row of `pred` (one every call meets) changes the key: checked again,
    // and now safe.
    c.update(
        "pred",
        "(spec pred : (-> Int Int) (requires pos (fn (n) (eq n n))) (prop smaller (fn (n) (< (pred n) n))))",
    )
    .unwrap();
    let rs = prove_all(&mut c, "back");
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
    assert_eq!(c.cache_rows().unwrap().preconditions.len(), 2);
    // And back again: the first row is the cached one again, no solver needed.
    c.update("pred", LIB.lines().nth(1).unwrap()).unwrap();
    let back_again = warnings(
        &check_with(&mut c, "back", Some(slow())),
        "spec.precondition",
    );
    assert_eq!(back_again, first);
}

#[test]
fn a_changed_caller_is_checked_again() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    assert_eq!(
        warnings(&prove_all(&mut c, "back"), "spec.precondition").len(),
        1
    );
    c.update("back", "(def back (fn (n) (if (> n 0) (pred n) n)))")
        .unwrap();
    assert!(warnings(&prove_all(&mut c, "back"), "spec.precondition").is_empty());
}

#[test]
fn no_warnings_without_prove() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    let rs = check_with(&mut c, "back", None);
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
    // Not even a cached one: the checks run only under `prove`.
    assert_eq!(
        warnings(&prove_all(&mut c, "back"), "spec.precondition").len(),
        1
    );
    let rs = check_with(&mut c, "back", None);
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
}

#[test]
fn only_the_callers_own_body_counts() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `outer` calls `mid`, which has no spec and calls `pred` unguarded: that call is in
    // `mid`'s body, not `outer`'s, and `mid` is not being checked.
    let mut c = cb(&format!(
        "{LIB}
(def mid (fn (n) (pred n)))
(def outer (fn (n) (mid n)))
(spec outer : (-> Int Int) (prop any (fn (n) (eq (outer n) (outer n)))))"
    ));
    let rs = prove_all(&mut c, "outer");
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
    // Nor does a law's body: laws are not callers.
    let mut c = cb(&format!(
        "{LIB}
(law uses-pred (fn (n) (eq (pred n) (pred n))))"
    ));
    let rs = prove_all(&mut c, "uses-pred");
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
}

#[test]
fn warnings_go_on_the_callers_first_result_only() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!(
        "{LIB}
(def back (fn (n) (pred n)))
(spec back : (-> Int Int) (prop a (fn (n) (eq (back n) (back n)))) (prop b (fn (n) (eq (back n) (pred n)))))"
    ));
    let rs = prove_all(&mut c, "back");
    let on = |name: &str| {
        rs.iter()
            .find(|r| r.property == name)
            .unwrap()
            .warnings
            .iter()
            .filter(|w| w.code == "spec.precondition")
            .count()
    };
    assert_eq!((on("back/a"), on("back/b")), (1, 0), "{rs:?}");
}

#[test]
fn a_model_replay_does_not_confirm_is_a_mismatch() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // Sabotaged, `(+ 0 n)` is encoded as `0 - n`: the solver thinks a negative `n` passes the
    // guard and reaches `(pred n)`; the interpreter, replaying it, never reaches the call.
    let mut c = cb(&format!(
        "{LIB}
(def skewed (fn (n) (if (> (+ 0 n) 0) (pred n) 0)))
(spec skewed : (-> Int Int) (prop any (fn (n) (eq (skewed n) (skewed n)))))"
    ));
    let sabotaged = ProveConfig {
        sabotage: true,
        ..cfg()
    };
    let rs = check_with(&mut c, "skewed", Some(sabotaged));
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
    let ms = warnings(&rs, "check.smt_mismatch");
    assert_eq!(ms.len(), 1, "{rs:?}");
    assert!(
        ms[0].contains("`skewed`") && ms[0].contains("pred/pos"),
        "{}",
        ms[0]
    );
    // Nothing is cached for it.
    assert!(c.cache_rows().unwrap().preconditions.is_empty());
    // Unsabotaged, the call is safe.
    assert!(warnings(&prove_all(&mut c, "skewed"), "spec.precondition").is_empty());
}

fn report(c: &mut Codebase, scope: Scope, prove: ProveConfig) -> alang_check::CheckReport {
    let cfg = CheckConfig {
        time: Duration::from_secs(120),
        prove: Some(prove),
        ..Default::default()
    };
    alang_check::check_report(c, &scope, &cfg).unwrap()
}

fn unchecked(r: &alang_check::CheckReport) -> Vec<&str> {
    r.unchecked_callers
        .iter()
        .map(|u| u.caller.as_str())
        .collect()
}

#[test]
fn equal_callers_and_renames_are_named_as_they_are_now() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `back2` has `back`'s body, so they are one member: one cached row, two names.
    let mut c = cb(&format!(
        "{LIB}\n{BACK}
(def back2 (fn (n) (pred n)))
(spec back2 : (-> Int Int) (prop also (fn (n) (eq (back2 n) (back2 n)))))"
    ));
    let ws = warnings(&prove_all(&mut c, "back"), "spec.precondition");
    assert!(
        ws[0].starts_with("`back` calls `pred` at back/body"),
        "{ws:?}"
    );
    let ws = warnings(&prove_all(&mut c, "back2"), "spec.precondition");
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert!(
        ws[0].starts_with("`back2` calls `pred` at back2/body"),
        "{ws:?}"
    );
    // Checked together, each target's first result has its own.
    let rs = report(&mut c, Scope::All, cfg()).results;
    let on = |prop: &str| -> Vec<String> {
        rs.iter()
            .find(|r| r.property == prop)
            .unwrap()
            .warnings
            .iter()
            .filter(|w| w.code == "spec.precondition")
            .map(|w| w.message.clone())
            .collect()
    };
    assert!(on("back/any")[0].starts_with("`back` calls"), "{rs:?}");
    assert!(on("back2/also")[0].starts_with("`back2` calls"), "{rs:?}");
    // Renames: the cached row is shown with today's names.
    c.rename(alang_store::Kind::Term, "back2", "back3").unwrap();
    c.rename(alang_store::Kind::Term, "pred", "dec").unwrap();
    let ws = warnings(
        &check_with(&mut c, "back3", Some(slow())),
        "spec.precondition",
    );
    assert_eq!(ws.len(), 1, "{ws:?}");
    assert!(
        ws[0].starts_with("`back3` calls `dec` at back3/body")
            && ws[0].ends_with("`dec/pos` rejects"),
        "{ws:?}"
    );
}

#[test]
fn a_caller_may_assume_its_own_requires() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // A18: `back`'s own callers must give it a positive `n`, so its call is fine.
    let mut c = cb(&format!(
        "{LIB}
(def back (fn (n) (pred n)))
(spec back : (-> Int Int) (requires pos (fn (n) (> n 0))) (prop any (fn (n) (eq (back n) (back n)))))"
    ));
    let r = report(&mut c, Scope::Named("back".into()), cfg());
    assert!(
        warnings(&r.results, "spec.precondition").is_empty(),
        "{:?}",
        r.results
    );
    assert!(
        warnings(&r.results, "check.smt_mismatch").is_empty(),
        "{:?}",
        r.results
    );
    assert!(r.unchecked_callers.is_empty(), "{:?}", r.unchecked_callers);
    assert_eq!(c.cache_rows().unwrap().preconditions.len(), 1);
}

#[test]
fn a_callees_division_is_safe_under_its_requires() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // A19: `recip` divides by its input, which its requires keeps nonzero.
    let mut c = cb("(def recip (fn (n) (/ 100 n)))
(spec recip : (-> Int Int) (requires nz (fn (n) (not (eq n 0)))))
(def bad (fn (n) (recip n)))
(spec bad : (-> Int Int) (prop any (fn (n) (eq n n))))
(def good (fn (n) (if (eq n 0) 0 (recip n))))
(spec good : (-> Int Int) (prop any (fn (n) (eq (good n) (good n)))))");
    let r = report(&mut c, Scope::Named("bad".into()), cfg());
    let ws = warnings(&r.results, "spec.precondition");
    assert_eq!(ws.len(), 1, "{:?} {:?}", r.results, r.unchecked_callers);
    assert!(
        ws[0].starts_with("`bad` calls `recip` at bad/body") && ws[0].contains("with (0)"),
        "{ws:?}"
    );
    let r = report(&mut c, Scope::Named("good".into()), cfg());
    assert!(
        warnings(&r.results, "spec.precondition").is_empty(),
        "{:?}",
        r.results
    );
    assert!(r.unchecked_callers.is_empty(), "{:?}", r.unchecked_callers);
}

#[test]
fn a_replay_out_of_budget_is_undecided() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    let cfg = CheckConfig {
        time: Duration::from_secs(120),
        prove: Some(cfg()),
        trial: alang_interp::Config {
            max_steps: 1,
            ..CheckConfig::default().trial
        },
        ..Default::default()
    };
    let r = alang_check::check_report(&mut c, &Scope::Named("back".into()), &cfg).unwrap();
    assert!(
        warnings(&r.results, "spec.precondition").is_empty(),
        "{:?}",
        r.results
    );
    assert!(
        warnings(&r.results, "check.smt_mismatch").is_empty(),
        "{:?}",
        r.results
    );
    assert!(c.cache_rows().unwrap().preconditions.is_empty());
    assert_eq!(unchecked(&r), ["back"], "{:?}", r.unchecked_callers);
}

#[test]
fn callers_that_could_not_be_checked_are_reported() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `shout` calls `pred` but uses a String: outside the fragment, so unchecked. `len` uses
    // one too but calls no callee with requires; `safe` is checked.
    let mut c = cb(&format!(
        "{LIB}
(def shout (fn (s n) (if (eq (string-length s) 0) (pred n) n)))
(spec shout : (-> String Int Int) (prop any (fn (s n) (eq (shout s n) (shout s n)))))
(def len (fn (s) (string-length s)))
(spec len : (-> String Int) (prop any (fn (s) (eq (len s) (len s)))))
(def safe (fn (n) (if (> n 0) (pred n) 0)))
(spec safe : (-> Int Int) (prop any (fn (n) (eq (safe n) (safe n)))))"
    ));
    let r = report(&mut c, Scope::All, cfg());
    assert_eq!(unchecked(&r), ["shout"], "{:?}", r.unchecked_callers);
    assert!(
        r.unchecked_callers[0].reason.contains("String"),
        "{:?}",
        r.unchecked_callers
    );
    // Never without a solver: `check.no_solver` says it.
    let none = ProveConfig {
        solver: Some("none".into()),
        ..cfg()
    };
    let r = report(&mut c, Scope::All, none);
    assert!(r.unchecked_callers.is_empty(), "{:?}", r.unchecked_callers);
    // Nor for a cached caller: `safe`'s row is used.
    let r = report(&mut c, Scope::Named("safe".into()), slow());
    assert!(r.unchecked_callers.is_empty(), "{:?}", r.unchecked_callers);
    // An undecided query is reported.
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    let r = report(&mut c, Scope::Named("back".into()), slow());
    assert_eq!(unchecked(&r), ["back"], "{:?}", r.unchecked_callers);
}

const BACK_POS: &str = "(spec back : (-> Int Int) (requires pos (fn (n) (> n 0))) (prop any (fn (n) (eq (back n) (back n)))))";

#[test]
fn the_callers_own_requires_are_in_the_key() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // A cached warning goes once `back`'s spec gains `pos` (A18), and comes back without it.
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    assert_eq!(
        warnings(&prove_all(&mut c, "back"), "spec.precondition").len(),
        1
    );
    c.update("back", BACK_POS).unwrap();
    assert!(warnings(&prove_all(&mut c, "back"), "spec.precondition").is_empty());
    c.update("back", BACK.lines().nth(1).unwrap()).unwrap();
    assert_eq!(
        warnings(&prove_all(&mut c, "back"), "spec.precondition").len(),
        1
    );
    // The reverse order, from a fresh image.
    let mut c = cb(&format!("{LIB}\n(def back (fn (n) (pred n)))\n{BACK_POS}"));
    assert!(warnings(&prove_all(&mut c, "back"), "spec.precondition").is_empty());
    c.update("back", BACK.lines().nth(1).unwrap()).unwrap();
    assert_eq!(
        warnings(&prove_all(&mut c, "back"), "spec.precondition").len(),
        1
    );
}

#[test]
fn equal_bodies_with_different_own_requires_are_checked_apart() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let src = format!(
        "{LIB}\n{BACK}
(def back2 (fn (n) (pred n)))
(spec back2 : (-> Int Int) (requires pos (fn (n) (> n 0))) (prop also (fn (n) (eq (back2 n) (back2 n)))))"
    );
    let count = |rs: &[CheckResult], prop: &str| {
        rs.iter()
            .find(|r| r.property == prop)
            .unwrap()
            .warnings
            .iter()
            .filter(|w| w.code == "spec.precondition")
            .count()
    };
    // Together in one call (one member, two names).
    let mut c = cb(&src);
    let rs = report(&mut c, Scope::All, cfg()).results;
    assert_eq!(
        (count(&rs, "back/any"), count(&rs, "back2/also")),
        (1, 0),
        "{rs:?}"
    );
    // Apart, each from its own cache row, in either order.
    let mut c = cb(&src);
    assert!(warnings(&prove_all(&mut c, "back2"), "spec.precondition").is_empty());
    assert_eq!(
        warnings(&prove_all(&mut c, "back"), "spec.precondition").len(),
        1
    );
    assert!(
        warnings(
            &check_with(&mut c, "back2", Some(slow())),
            "spec.precondition"
        )
        .is_empty()
    );
}

#[test]
fn a_callees_requires_assumed_under_its_division_is_in_the_key() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // `uses` calls `pred` itself and `recip` through `mid`: recip's division is safe only
    // under its requires (A19). Weakening that requires leaves `uses`' call sites as they
    // were, but its division is no longer provably safe: checked again, and unchecked.
    let mut c = cb(&format!(
        "{LIB}
(def recip (fn (n) (/ 100 n)))
(spec recip : (-> Int Int) (requires nz (fn (n) (not (eq n 0)))))
(def mid (fn (n) (recip n)))
(def uses (fn (n) (+ (pred n) (mid n))))
(spec uses : (-> Int Int) (prop any (fn (n) (eq n n))))"
    ));
    let r = report(&mut c, Scope::Named("uses".into()), cfg());
    assert_eq!(
        warnings(&r.results, "spec.precondition").len(),
        1,
        "{:?}",
        r.results
    );
    assert!(r.unchecked_callers.is_empty(), "{:?}", r.unchecked_callers);
    c.update(
        "recip",
        "(spec recip : (-> Int Int) (requires nz (fn (n) (eq n n))))",
    )
    .unwrap();
    let r = report(&mut c, Scope::Named("uses".into()), cfg());
    assert!(
        warnings(&r.results, "spec.precondition").is_empty(),
        "{:?}",
        r.results
    );
    assert_eq!(unchecked(&r), ["uses"], "{:?}", r.unchecked_callers);
    assert!(
        r.unchecked_callers[0].reason.contains("division by zero"),
        "{:?}",
        r.unchecked_callers
    );
}

#[test]
fn a_cached_caller_is_shown_past_the_deadline() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    let mut c = cb(&format!("{LIB}\n{BACK}"));
    let first = warnings(&prove_all(&mut c, "back"), "spec.precondition");
    assert_eq!(first.len(), 1);
    // No time at all: nothing runs, but the cached row is shown, and nothing is "out of time".
    let cfg = CheckConfig {
        time: Duration::ZERO,
        prove: Some(slow()),
        ..Default::default()
    };
    let r = alang_check::check_report(&mut c, &Scope::Named("back".into()), &cfg).unwrap();
    assert_eq!(
        warnings(&r.results, "spec.precondition"),
        first,
        "{:?}",
        r.results
    );
    assert!(r.unchecked_callers.is_empty(), "{:?}", r.unchecked_callers);
}

#[test]
fn a_call_in_a_letrec_body_is_checked_at_its_node() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // The call to `pred` is the letrec's body, after both members' nodes in preorder: the
    // harness guards it by its NodeId, so a replay that does not confirm (a mismatch) would
    // mean `rebuild` and `preorder` disagree.
    let mut c = cb(&format!(
        "{LIB}
(def loc (fn (n) (letrec ((f (fn (m) (+ m 1))) (g (fn (m) (f (f m))))) (pred (g n)))))
(spec loc : (-> Int Int) (prop any (fn (n) (eq (loc n) (loc n)))))"
    ));
    let rs = prove_all(&mut c, "loc");
    assert!(warnings(&rs, "check.smt_mismatch").is_empty(), "{rs:?}");
    let ws = warnings(&rs, "spec.precondition");
    assert_eq!(ws.len(), 1, "{rs:?}");
    assert!(ws[0].contains("`loc` calls `pred`"), "{}", ws[0]);
    assert!(
        ws[0].contains(" at loc/body/fn-body/let-body with ("),
        "{}",
        ws[0]
    );
    // The replayed argument, (g n) = n + 2: one the row rejects.
    let arg = ws[0]
        .split(" with (")
        .nth(1)
        .and_then(|s| s.split(')').next())
        .unwrap_or_else(|| panic!("no argument values: {}", ws[0]));
    let x: i64 = arg
        .parse()
        .unwrap_or_else(|_| panic!("not an Int: {arg} in {}", ws[0]));
    assert!(x <= 0, "{}", ws[0]);
    // Guarded inside the body, the call is safe.
    let mut c = cb(&format!(
        "{LIB}
(def loc (fn (n) (letrec ((f (fn (m) (+ m 1))) (g (fn (m) (f (f m))))) (let ((k (g n))) (if (> k 0) (pred k) 0)))))
(spec loc : (-> Int Int) (prop any (fn (n) (eq (loc n) (loc n)))))"
    ));
    let rs = prove_all(&mut c, "loc");
    assert!(warnings(&rs, "spec.precondition").is_empty(), "{rs:?}");
    assert!(warnings(&rs, "check.smt_mismatch").is_empty(), "{rs:?}");
}

#[test]
fn a_call_with_requires_in_a_local_function_is_checked_over_its_arguments() {
    if alang_smt::test_solver().is_none() {
        return;
    }
    // A call inside a letrec member is posed over the member's own parameters (LR1): guarded
    // there, it is checked, and the caller's row is cached.
    let mut c = cb(&format!(
        "{LIB}
(def loc (fn (n) (letrec ((f (fn (m) (if (> m 0) (pred m) 0)))) (f n))))
(spec loc : (-> Int Int) (prop any (fn (n) (eq (loc n) (loc n)))))"
    ));
    let r = report(&mut c, Scope::Named("loc".into()), cfg());
    assert!(r.unchecked_callers.is_empty(), "{:?}", r.unchecked_callers);
    assert!(
        r.results
            .iter()
            .flat_map(|r| &r.warnings)
            .all(|w| w.code != "spec.precondition"),
        "{:?}",
        r.results
    );
    assert_eq!(c.cache_rows().unwrap().preconditions.len(), 1);
    // Unguarded, some argument of `f` breaks `pred/pos`. That model is not one of `loc`'s
    // inputs, so it can't be replayed: the caller is unchecked, and says why, never passed
    // over in silence. Its own body's call is still checked, and warned.
    let mut c = cb(&format!(
        "{LIB}
(def loc (fn (n) (+ (pred (- 0 (* n n))) (letrec ((f (fn (m) (pred m)))) (f n)))))
(spec loc : (-> Int Int) (prop any (fn (n) (eq (loc n) (loc n)))))"
    ));
    let r = report(&mut c, Scope::Named("loc".into()), cfg());
    assert_eq!(unchecked(&r), ["loc"], "{:?}", r.unchecked_callers);
    assert_eq!(
        r.unchecked_callers[0].reason,
        "the call of `pred` against `pred/pos` in a local function: an argument of that \
         function may break the row, and it can't be replayed from `loc`'s inputs"
    );
    let ws: Vec<&str> = r
        .results
        .iter()
        .flat_map(|r| &r.warnings)
        .filter(|w| w.code == "spec.precondition")
        .map(|w| w.message.as_str())
        .collect();
    assert_eq!(ws.len(), 1, "{:?}", r.results);
    assert!(
        ws[0].contains(" at loc/body/fn-body/arg[0] with ("),
        "{}",
        ws[0]
    );
    assert!(c.cache_rows().unwrap().preconditions.is_empty());
}
