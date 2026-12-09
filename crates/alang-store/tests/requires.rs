//! `requires` rows in specs (V6).

const PINNED: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(spec append : (forall (a) (-> (List a) (List a) (List a)))
  (prop nil-left (fn (ys) (eq (append (Nil) ys) ys)))
  (prop assoc (fn (xs ys zs) (eq (append (append xs ys) zs) (append xs (append ys zs))))))
(spec max : (-> Int Int Int) (prop upper (fn (a b) (>= (max a b) a))))
(law refl (fn (x) (eq x x)))";

#[test]
fn existing_spec_and_law_hashes_are_pinned() {
    let mut cb = alang_store::Codebase::open_in_memory().unwrap();
    cb.define(PINNED).unwrap();
    let got: Vec<(String, String)> = ["append/nil-left", "append/assoc", "max/upper"]
        .iter()
        .map(|n| {
            let m = cb
                .current_member(alang_store::Kind::Spec, n)
                .unwrap()
                .unwrap();
            (n.to_string(), m.hash.to_string())
        })
        .chain(std::iter::once((
            "refl".to_string(),
            cb.current_member(alang_store::Kind::Law, "refl")
                .unwrap()
                .unwrap()
                .hash
                .to_string(),
        )))
        .collect();
    // Printed once on the unmodified tree, then pinned: these must never change (spec §4).
    let want: &[(&str, &str)] = &[
        (
            "append/nil-left",
            "f15911b42c69d7b700e68c6f915cc2d5dc5995b2325890fd60ef126ce99d0001",
        ),
        (
            "append/assoc",
            "e912bd878dfbf01d102d1a04d99166ef7181ae7689b7bb316475a78ce6d064a8",
        ),
        (
            "max/upper",
            "84e3f21aa17a7c011a6975e841ba1afa42605b7fd8e22011d563adc90bf19fc0",
        ),
        (
            "refl",
            "623883fc6391ea3a960040fd4b1ae566d35b881257e55c7ba28520e7fab1739c",
        ),
    ];
    if want.is_empty() {
        panic!("pin these: {got:#?}")
    }
    assert_eq!(got.len(), want.len());
    for ((n, h), (wn, wh)) in got.iter().zip(want) {
        assert_eq!((n.as_str(), h.as_str()), (*wn, *wh));
    }
}

use alang_store::{Codebase, Kind};

const BASE: &str = "(data (List a) (Nil) (Cons a (List a)))
(def len (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (len r))))))";

const PRED: &str = "(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))) \
    (prop smaller (fn (n) (< (pred n) n))))";

fn cb() -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(BASE).unwrap();
    c
}

fn names(ps: Vec<alang_store::PropInfo>) -> Vec<String> {
    ps.into_iter().map(|p| p.name).collect()
}

#[test]
fn a_requires_row_is_stored_viewed_and_not_a_property() {
    let mut c = cb();
    let d = c.define(PRED).unwrap();
    let pos = d.items.iter().find(|i| i.name == "pred/pos").unwrap();
    assert_eq!(pos.kind, Kind::Spec);
    assert_eq!(
        pos.type_text, "(-> Int Bool)",
        "its own type, no self parameter"
    );
    let smaller = d.items.iter().find(|i| i.name == "pred/smaller").unwrap();
    assert_eq!(smaller.type_text, "(-> Int Bool)");
    assert_eq!(names(c.props().unwrap()), ["pred/smaller"]);
    assert_eq!(names(c.requires("pred").unwrap()), ["pred/pos"]);
    assert_eq!(names(c.spec_props("pred").unwrap()), ["pred/smaller"]);
    let r = c.requires("pred").unwrap().remove(0);
    assert_eq!((r.kind, r.target.as_deref()), (Kind::Spec, Some("pred")));
    let src = c.spec_source("pred").unwrap().unwrap();
    assert!(src.contains("(requires pos (fn (n) (> n 0)))"), "{src}");
    assert!(src.find("(requires").unwrap() < src.find("(prop").unwrap());
}

#[test]
fn bad_requires_rows_are_refused() {
    for (row, why) in [
        ("(requires two (fn (a b) true))", "inputs"),
        ("(requires num (fn (n) n))", "Bool"),
        (
            "(requires loud (fn (n) (let ((u (println \"x\"))) true)))",
            "pure and total",
        ),
        ("(requires notfn true)", "inputs"),
    ] {
        let mut c = cb();
        let r = c.define(&format!("(spec pred : (-> Int Int) {row})"));
        let ds = r.err().unwrap();
        assert_eq!(ds[0].code, "spec.bad_requires", "{row}: {ds:?}");
        assert!(ds[0].message.contains(why), "{row}: {}", ds[0].message);
        let rname = row.split_whitespace().nth(1).unwrap();
        assert_eq!(
            ds[0].path.as_deref(),
            Some(format!("pred/{rname}/body").as_str())
        );
    }
}

#[test]
fn a_divergent_requires_is_not_total() {
    let mut c = cb();
    c.define("(def spin (fn (n) (if (eq n 0) true (spin (+ n 1)))))")
        .unwrap();
    let ds = c
        .define("(spec pred : (-> Int Int) (requires r (fn (n) (spin n))))")
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.bad_requires", "{ds:?}");
    assert!(
        ds[0].message.contains("pure and total"),
        "{}",
        ds[0].message
    );
}

#[test]
fn a_requires_only_spec_and_a_polymorphic_requires_are_accepted() {
    let mut c = cb();
    let d = c
        .define(
            "(spec head : (forall (a) (-> (List a) a)) \
             (requires nonempty (fn (xs) (> (len xs) 0))))",
        )
        .unwrap();
    assert_eq!(d.items[0].type_text, "(forall (a) (-> (List a) Bool))");
    assert_eq!(c.requires("head").unwrap().len(), 1);
    assert!(c.props().unwrap().is_empty());
    assert!(c.spec_props("head").unwrap().is_empty());
}

#[test]
fn a_requires_row_leaves_out_type_variables_only_the_result_uses() {
    let mut c = cb();
    // `e` appears only in the result, which the row replaces with Bool: the row is checked
    // without it (it was refused as declaring an unused variable). `a` is in the argument
    // `(List a)` and stays.
    let d = c
        .define(
            "(spec run : (forall (e a) (-> Int (List a) (-> Unit (! e Int)))) \
             (requires pos (fn (n xs) (> n 0))))",
        )
        .unwrap();
    assert_eq!(d.items[0].type_text, "(forall (a) (-> Int (List a) Bool))");
    assert_eq!(
        names(c.requires("run").unwrap()),
        vec!["run/pos".to_string()]
    );
    // In `mk`, `e` is again only in the result and is dropped, and a property is guarded by
    // the row as before.
    c.define(
        "(def mk (fn (n) (fn (u) n))) \
         (spec mk : (forall (e) (-> Int (-> Unit (! e Int)))) \
         (requires pos (fn (n) (> n 0))) (prop same (fn (n) (eq ((mk n) unit) n))))",
    )
    .unwrap();
    assert_eq!(names(c.requires("mk").unwrap()), vec!["mk/pos".to_string()]);
    assert_eq!(
        names(c.spec_props("mk").unwrap()),
        vec!["mk/same".to_string()]
    );
}

#[test]
fn a_requires_row_keeps_a_type_variable_an_input_uses_only_in_its_effect_row() {
    let mut c = cb();
    // `e` is in the argument `(-> Int (! e Int))`'s effect row and stays (the row is checked
    // with it bound); `r` is only in the result and is dropped. The printed type elides `e`,
    // as the display form elides every row variable that occurs once.
    let d = c
        .define(
            "(spec app : (forall (e r) (-> (-> Int (! e Int)) Int (! e r))) \
             (requires pos (fn (f n) (> n 0))))",
        )
        .unwrap();
    assert_eq!(d.items[0].type_text, "(-> (-> Int Int) Int Bool)");
}

#[test]
fn a_requires_row_named_like_a_prop_is_refused() {
    let mut c = cb();
    let ds = c
        .define("(spec pred : (-> Int Int) (requires p (fn (n) true)) (prop p (fn (n) true)))")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.duplicate_prop", "{ds:?}");
}

#[test]
fn requires_rows_lock_export_and_import() {
    let mut c = cb();
    c.define(PRED).unwrap();
    c.lock("pred").unwrap();
    assert!(c.locks().unwrap().iter().any(|l| l.name == "pred/pos"));
    let srcs = c.sources().unwrap();
    let mut d = Codebase::open_in_memory().unwrap();
    d.import_batches(&srcs.iter().map(|s| s.source.as_str()).collect::<Vec<_>>())
        .unwrap();
    assert_eq!(d.requires("pred").unwrap().len(), 1);
    assert_eq!(
        d.current_member(Kind::Spec, "pred/pos").unwrap(),
        c.current_member(Kind::Spec, "pred/pos").unwrap()
    );
    assert_eq!(
        d.current_member(Kind::Spec, "pred/smaller").unwrap(),
        c.current_member(Kind::Spec, "pred/smaller").unwrap()
    );
}

#[test]
fn a_locked_requires_row_cannot_change_or_go() {
    let mut c = cb();
    c.define(PRED).unwrap();
    c.lock("pred/pos").unwrap();
    let smaller = "(prop smaller (fn (n) (< (pred n) n)))";
    let changed = format!("(spec pred : (-> Int Int) (requires pos (fn (n) (> n 1))) {smaller})");
    assert_eq!(
        c.update("pred", &changed).unwrap_err()[0].code,
        "spec.locked"
    );
    let dropped = format!("(spec pred : (-> Int Int) {smaller})");
    assert_eq!(
        c.update("pred", &dropped).unwrap_err()[0].code,
        "spec.locked"
    );
    // A change to an unlocked row is allowed.
    let other = "(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))) \
        (prop smaller (fn (n) (<= (pred n) n))))";
    c.update("pred", other).unwrap();
    assert_eq!(names(c.requires("pred").unwrap()), ["pred/pos"]);
}

#[test]
fn update_adds_and_removes_requires_rows() {
    let mut c = cb();
    c.define("(spec pred : (-> Int Int) (prop smaller (fn (n) (< (pred n) n))))")
        .unwrap();
    c.update("pred", PRED).unwrap();
    assert_eq!(names(c.requires("pred").unwrap()), ["pred/pos"]);
    c.update(
        "pred",
        "(spec pred : (-> Int Int) (prop smaller (fn (n) (< (pred n) n))))",
    )
    .unwrap();
    assert!(c.requires("pred").unwrap().is_empty());
    assert_eq!(c.current_member(Kind::Spec, "pred/pos").unwrap(), None);
}

#[test]
fn renaming_the_target_moves_its_requires_rows_and_history_works() {
    let mut c = cb();
    c.define("(def pred (fn (n) (- n 1)))").unwrap();
    c.define(PRED).unwrap();
    c.rename(Kind::Term, "pred", "dec").unwrap();
    assert!(c.requires("pred").unwrap().is_empty());
    assert_eq!(names(c.requires("dec").unwrap()), ["dec/pos"]);
    let src = c.spec_source("dec").unwrap().unwrap();
    assert!(src.contains("(requires pos (fn (n) (> n 0)))"), "{src}");
    let h = c.history("dec/pos").unwrap();
    assert!(!h.is_empty(), "{h:?}");
}

#[test]
fn a_requires_row_follows_a_helper_it_calls() {
    let mut c = cb();
    c.define("(def ok? (fn (n) (> n 0)))").unwrap();
    c.define("(spec pred : (-> Int Int) (requires r (fn (n) (ok? n))))")
        .unwrap();
    let before = c.current_member(Kind::Spec, "pred/r").unwrap();
    c.update("ok?", "(def ok? (fn (n) (> n 1)))").unwrap();
    let after = c.current_member(Kind::Spec, "pred/r").unwrap();
    assert_ne!(before, after);
    assert_eq!(names(c.requires("pred").unwrap()), ["pred/r"]);
}

#[test]
fn a_requires_row_has_a_source_map() {
    let mut c = cb();
    c.define("(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))")
        .unwrap();
    let m = c.current_member(Kind::Spec, "pred/pos").unwrap().unwrap();
    let map = c.source_map(&m.hash, m.idx).unwrap();
    let paths: Vec<String> = (0..map.len() as u32)
        .map(|n| map.path(n).to_string())
        .collect();
    assert_eq!(paths[0], "pred/pos/body");
    assert!(
        paths.iter().any(|p| p == "pred/pos/body/fn-body"),
        "{paths:?}"
    );
    assert!(paths.iter().all(|p| !p.contains("/expr")), "{paths:?}");
}

#[test]
fn the_debugger_can_probe_a_requires_row() {
    let mut c = cb();
    c.define("(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))")
        .unwrap();
    let m = c.current_member(Kind::Spec, "pred/pos").unwrap().unwrap();
    let map = c.source_map(&m.hash, m.idx).unwrap();
    let node = (0..map.len() as u32)
        .find(|&n| map.path(n).to_string() == "pred/pos/body/fn-body")
        .unwrap();
    let cx = c.eval_context().unwrap();
    let p = c
        .debug_probe(
            &cx,
            alang_store::ProbeAt::Member(m.hash, m.idx),
            node,
            "(+ n 1)",
        )
        .unwrap_or_else(|d| panic!("{d:#?}"));
    assert_eq!(p.type_text, "Int");
}

#[test]
fn a_requires_row_naming_itself_is_an_unknown_variable() {
    for call in ["(f/r t)", "(f/r (Cons 1 xs))"] {
        let mut c = cb();
        let src = format!(
            "(spec f : (-> (List Int) Int) \
             (requires r (fn (xs) (match xs ((Nil) true) ((Cons _ t) {call})))))"
        );
        let ds = c.define(&src).unwrap_err();
        assert_eq!(ds[0].code, "resolve.unknown_var", "{call}: {ds:?}");
        let path = ds[0].path.as_deref().unwrap();
        assert!(path.starts_with("f/r/body/fn-body/"), "{call}: {path}");
    }
    // As a property naming itself is.
    let mut c = cb();
    let ds = c
        .define("(spec f : (-> (List Int) Int) (prop p (fn (xs) (f/p xs))))")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var", "{ds:?}");
}

fn todo_reasons(c: &Codebase) -> Vec<String> {
    c.todo().unwrap().into_iter().map(|t| t.reason).collect()
}

#[test]
fn a_requires_only_spec_raises_its_todos() {
    let mut c = cb();
    c.define("(spec pred : (-> Int Int) (requires pos (fn (n) (> n 0))))")
        .unwrap();
    let rs = todo_reasons(&c);
    assert!(
        rs.iter()
            .any(|r| r.starts_with("spec.unimplemented: `pred`")),
        "{rs:?}"
    );
    c.define("(def pred (fn (b) (if b 1 0)))").unwrap();
    let rs = todo_reasons(&c);
    assert!(
        rs.iter().any(|r| r.starts_with("spec.type_mismatch:")),
        "{rs:?}"
    );
    assert!(
        !rs.iter().any(|r| r.starts_with("spec.unimplemented")),
        "{rs:?}"
    );
    c.update("pred", "(def pred (fn (n) (- n 1)))").unwrap();
    assert!(todo_reasons(&c).is_empty(), "{:?}", todo_reasons(&c));
}

#[test]
fn no_hint_suggests_a_spec_row() {
    let mut c = cb();
    let ds = c
        .define("(spec f : (-> Int Int) (requires s (fn (a) true)) (requires r (fn (a) (f/s a))))")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var", "{ds:?}");
    let hint = ds[0].hint.clone().unwrap_or_default();
    assert!(
        !hint.contains("`f/s`") && !hint.contains("`f/r`") && !hint.contains("#requires"),
        "{ds:?}"
    );
    assert!(!ds[0].message.contains("#requires"), "{ds:?}");
    // Nor a current requires row of another spec.
    c.define("(spec g : (-> Int Int) (requires q (fn (a) true)))")
        .unwrap();
    let ds = c
        .define("(spec f : (-> Int Int) (requires r (fn (a) (g/qq a))))")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var", "{ds:?}");
    assert!(
        !ds[0].hint.clone().unwrap_or_default().contains("`g/q`"),
        "{ds:?}"
    );
}

#[test]
fn other_type_errors_in_a_requires_row_are_ill_typed() {
    let mut c = cb();
    let ds = c
        .define(
            "(spec f : (-> (List Int) Int) \
             (requires r (fn (xs) (match xs ((Nil) true)))))",
        )
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.bad_requires", "{ds:?}");
    let m = &ds[0].message;
    assert!(
        m.starts_with("the requires row `r` of `f` is ill-typed: ") && m.contains("(at f/r/body"),
        "{m}"
    );
    assert!(!m.contains("#requires"), "{m}");
    assert_eq!(ds[0].path.as_deref(), Some("f/r/body"));
    // A wrong result in a tail position is about the result.
    let ds = c
        .define("(spec g : (-> Int Int) (requires r (fn (n) (if (> n 0) 1 2))))")
        .unwrap_err();
    assert!(ds[0].message.contains("must return Bool"), "{ds:?}");
}

#[test]
fn a_requires_row_survives_a_library_round_trip() {
    let mut src = Codebase::open_in_memory().unwrap();
    src.define(
        "(namespace mylib)\n(def dec (fn (n) (- n 1)))\n\
         (spec dec : (-> Int Int) (requires pos (fn (n) (> n 0))) \
         (prop smaller (fn (n) (< (dec n) n))))",
    )
    .unwrap();
    let b = src.pack("mylib", None, Some("1.0.0")).unwrap();
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&b, None, "test").unwrap();
    assert_eq!(
        names(c.requires("lib.mylib.dec").unwrap()),
        ["lib.mylib.dec/pos"]
    );
    assert_eq!(
        src.current_member(Kind::Spec, "mylib.dec/pos").unwrap(),
        c.current_member(Kind::Spec, "lib.mylib.dec/pos").unwrap()
    );
}

// ---- Task 2: the guard (A3, A4) ----

const QUOT: &str = "(def quot (fn (a b) (/ a b)))";

fn member(c: &Codebase, name: &str) -> alang_store::MemberRef {
    c.current_member(Kind::Spec, name).unwrap().unwrap()
}

/// Whether spec row `row` (defined by `src` in a fresh codebase, without requires rows) calls
/// its subject on its first `n` inputs.
fn subject_call(src: &str, row: &str, n: usize) -> bool {
    let mut c = cb();
    c.define("(effect (State s) (get : (-> s)) (put : (-> s Unit)))")
        .unwrap();
    c.define("(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))")
        .unwrap();
    c.define(src).unwrap_or_else(|d| panic!("{d:?}"));
    let m = member(&c, row);
    let g = c.term_group(&m.hash).unwrap();
    alang_store::calls_subject_on_inputs(&g[m.idx as usize], n)
}

#[test]
fn the_calling_convention_is_exact() {
    let f = "(spec f : (-> Int Int)";
    let g = "(spec g : (-> Int Int Int)";
    assert!(subject_call(
        &format!("{f} (prop p (fn (x) (eq (f x) x))))"),
        "f/p",
        1
    ));
    assert!(subject_call(
        &format!("{g} (prop p (fn (x y z) (eq (g x y) z))))"),
        "g/p",
        2
    ));
    assert!(!subject_call(
        &format!("{g} (prop p (fn (x y) (eq (g y x) 0))))"),
        "g/p",
        2
    ));
    assert!(!subject_call(
        &format!("{g} (prop p (fn (x) (eq (g x x) 0))))"),
        "g/p",
        2
    ));
    assert!(!subject_call(
        &format!("{f} (prop p (fn (x) (eq (f (+ x 1)) 0))))"),
        "f/p",
        1
    ));
    assert!(!subject_call(
        &format!("{f} (prop p (fn (xs) (eq (map f xs) xs))))"),
        "f/p",
        1
    ));
    assert!(subject_call(
        &format!("{f} (prop p (fn (x) (let ((y (f x))) (eq y y)))))"),
        "f/p",
        1
    ));
    // A `let` that shadows the input: the call is not on the input.
    assert!(!subject_call(
        &format!("{f} (prop p (fn (x) (let ((x 5)) (eq (f x) x)))))"),
        "f/p",
        1
    ));
    assert!(subject_call(
        &format!("{f} (prop p (fn (x xs) (match xs ((Nil) true) ((Cons h t) (eq (f x) h))))))"),
        "f/p",
        1
    ));
    // Inside a handler clause: the clause's own binders (`v`, `k`) are counted.
    assert!(subject_call(
        &format!(
            "{f} (prop p (fn (x) (handle (eq (get) x) (put (v k) (k unit)) (get (k) (k (f x)))))))"
        ),
        "f/p",
        1
    ));
    // A `let` that shadows the subject: the call is not of the subject.
    assert!(!subject_call(
        &format!("{f} (prop p (fn (x) (let ((f (fn (y) y))) (eq (f x) x)))))"),
        "f/p",
        1
    ));
}

#[test]
fn adding_a_requires_row_moves_only_guarded_properties() {
    let mut c = cb();
    c.define(QUOT).unwrap();
    let props = "(prop bounded (fn (a b) (<= (quot a b) a))) \
        (prop swapped (fn (a b) (<= (quot b a) b)))";
    c.define(&format!("(spec quot : (-> Int Int Int) {props})"))
        .unwrap();
    let (bounded, swapped) = (member(&c, "quot/bounded"), member(&c, "quot/swapped"));
    c.update(
        "quot",
        &format!(
            "(spec quot : (-> Int Int Int) (requires nonzero (fn (a b) (not (eq b 0)))) {props})"
        ),
    )
    .unwrap();
    assert_ne!(member(&c, "quot/bounded"), bounded);
    assert_eq!(member(&c, "quot/swapped"), swapped);
    // The stored source stays the user's: the property's own row, no guard.
    let src = c.spec_source("quot").unwrap().unwrap();
    assert!(
        src.contains("(prop bounded (fn (a b) (<= (quot a b) a)))"),
        "{src}"
    );
    assert!(!src.contains("(if "), "{src}");
    // Removing it again restores the unguarded member.
    c.update("quot", &format!("(spec quot : (-> Int Int Int) {props})"))
        .unwrap();
    assert_eq!(member(&c, "quot/bounded"), bounded);
}

#[test]
fn a_requires_row_cannot_weaken_a_locked_guarded_property() {
    let mut c = cb();
    c.define("(def pred (fn (n) (- n 1)))").unwrap();
    c.define("(spec pred : (-> Int Int) (prop smaller (fn (n) (< (pred n) n))))")
        .unwrap();
    c.lock("pred/smaller").unwrap();
    let before = member(&c, "pred/smaller");
    let ds = c.update("pred", PRED).unwrap_err();
    assert_eq!(ds[0].code, "spec.locked", "{ds:?}");
    assert_eq!(member(&c, "pred/smaller"), before);
    assert!(c.requires("pred").unwrap().is_empty());
}

#[test]
fn a_helper_of_a_requires_row_moves_the_guarded_properties() {
    let spec = "(spec pred : (-> Int Int) (requires r (fn (n) (ok? n))) \
        (prop smaller (fn (n) (< (pred n) n))) \
        (prop other (fn (n) (eq (pred (+ n 0)) (pred (+ n 0))))))";
    let mut c = cb();
    c.define("(def ok? (fn (n) (> n 0)))\n(def pred (fn (n) (- n 1)))")
        .unwrap();
    c.define(spec).unwrap();
    let (r, smaller, other) = (
        member(&c, "pred/r"),
        member(&c, "pred/smaller"),
        member(&c, "pred/other"),
    );
    let up = c.update("ok?", "(def ok? (fn (n) (> n 1)))").unwrap();
    assert!(up.todo.is_empty(), "{:?}", up.todo);
    assert!(c.todo().unwrap().is_empty(), "{:?}", c.todo().unwrap());
    assert_ne!(member(&c, "pred/r"), r);
    assert_ne!(member(&c, "pred/smaller"), smaller);
    assert_eq!(member(&c, "pred/other"), other);
    // The same members as defining it afresh against the new helper.
    let mut fresh = cb();
    fresh
        .define("(def ok? (fn (n) (> n 1)))\n(def pred (fn (n) (- n 1)))")
        .unwrap();
    fresh.define(spec).unwrap();
    for row in ["pred/r", "pred/smaller", "pred/other"] {
        assert_eq!(member(&c, row), member(&fresh, row), "{row}");
    }
}

#[test]
fn a_broken_requires_row_sends_its_guarded_properties_to_todo() {
    let mut c = cb();
    c.define("(def ok? (fn (n) (> n 0)))\n(def pred (fn (n) (- n 1)))")
        .unwrap();
    c.define(
        "(spec pred : (-> Int Int) (requires r (fn (n) (ok? n))) \
         (prop smaller (fn (n) (< (pred n) n))) \
         (prop other (fn (n) (eq (pred (+ n 0)) (pred (+ n 0))))))",
    )
    .unwrap();
    let other = member(&c, "pred/other");
    // ok? now returns an Int: the requires row no longer checks.
    c.update("ok?", "(def ok? (fn (n) n))").unwrap();
    let todo: Vec<String> = c.todo().unwrap().into_iter().map(|t| t.name).collect();
    assert!(todo.contains(&"pred/r".to_string()), "{todo:?}");
    assert!(todo.contains(&"pred/smaller".to_string()), "{todo:?}");
    assert!(!todo.contains(&"pred/other".to_string()), "{todo:?}");
    assert_eq!(member(&c, "pred/other"), other);
}

const GUARDED: &str = "(spec quot : (-> Int Int Int) (requires nonzero (fn (a b) (not (eq b 0)))) \
    (prop p (fn (a b) (eq (quot a b) (/ a b)))))";

#[test]
fn a_guarded_property_has_a_source_map() {
    let mut c = cb();
    c.define(QUOT).unwrap();
    c.define(GUARDED).unwrap();
    let m = member(&c, "quot/p");
    let def = &c.term_group(&m.hash).unwrap()[m.idx as usize];
    let nodes = def.body.preorder();
    let map = c
        .source_map(&m.hash, m.idx)
        .unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(map.len(), nodes.len());
    let paths: Vec<String> = (0..map.len() as u32)
        .map(|n| map.path(n).to_string())
        .collect();
    // The unguarded property's paths, with the guard's nodes at the body root.
    let mut plain = cb();
    plain.define(QUOT).unwrap();
    plain
        .define("(spec quot : (-> Int Int Int) (prop p (fn (a b) (eq (quot a b) (/ a b)))))")
        .unwrap();
    let pm = member(&plain, "quot/p");
    let pmap = plain.source_map(&pm.hash, pm.idx).unwrap();
    let plain_paths: Vec<String> = (0..pmap.len() as u32)
        .map(|n| pmap.path(n).to_string())
        .collect();
    let guard = nodes
        .iter()
        .position(|h| matches!(h, alang_store::HCore::If(..)))
        .unwrap();
    // If, the guard's call (App App Ref Var Var), and the `true`.
    let added = 7;
    assert_eq!(paths.len(), plain_paths.len() + added);
    assert_eq!(paths[..guard], plain_paths[..guard]);
    assert!(
        paths[guard..guard + 6].iter().all(|p| p == "quot/p/body"),
        "{paths:?}"
    );
    assert_eq!(paths[guard + 6..paths.len() - 1], plain_paths[guard..]);
    assert_eq!(paths.last().unwrap(), "quot/p/body");
    for n in guard..guard + 6 {
        assert!(!map.is_stop(n as u32), "guard node {n} is a stop");
    }
    assert!(!map.is_stop(paths.len() as u32 - 1));
    // A division inside the body reports its own place and text (V5's site text).
    let div = (0..map.len() as u32)
        .find(|&n| map.text(n) == "(/ a b)")
        .unwrap();
    assert_eq!(map.path(div).to_string(), "quot/p/body/fn-body/arg[1]");
    assert_eq!(
        map.location(div),
        pmap.location(
            (0..pmap.len() as u32)
                .find(|&n| pmap.text(n) == "(/ a b)")
                .unwrap()
        )
    );
}

#[test]
fn the_debugger_can_probe_a_guarded_property() {
    let mut c = cb();
    c.define(QUOT).unwrap();
    c.define(GUARDED).unwrap();
    let m = member(&c, "quot/p");
    let def = &c.term_group(&m.hash).unwrap()[m.idx as usize];
    let nodes = def.body.preorder();
    let map = c.source_map(&m.hash, m.idx).unwrap();
    let cx = c.eval_context().unwrap();
    let probe = |node: u32| {
        c.debug_probe(
            &cx,
            alang_store::ProbeAt::Member(m.hash, m.idx),
            node,
            "(+ a b)",
        )
        .unwrap_or_else(|d| panic!("node {node}: {d:#?}"))
    };
    // Inside the body.
    let div = (0..map.len() as u32)
        .find(|&n| map.text(n) == "(/ a b)")
        .unwrap();
    assert_eq!(probe(div).type_text, "Int");
    // On the guard: reported at the body root, with the inputs in scope.
    let guard = nodes
        .iter()
        .position(|h| matches!(h, alang_store::HCore::If(..)))
        .unwrap() as u32;
    for n in [guard, guard + 1, map.len() as u32 - 1] {
        assert_eq!(map.path(n).to_string(), "quot/p/body");
        let p = probe(n);
        assert_eq!(p.type_text, "Int");
        let names: Vec<&str> = p.scope.iter().map(|(_, n, _)| n.as_str()).collect();
        assert!(names.ends_with(&["a", "b"]), "{names:?}");
    }
}

#[test]
fn a_hint_still_suggests_a_real_name() {
    let mut c = cb();
    c.define("(def pred/helper (fn (n) (> n 0)))").unwrap();
    let ds = c
        .define("(spec pred : (-> Int Int) (requires r (fn (n) (pred/helpr n))))")
        .unwrap_err();
    assert_eq!(ds[0].code, "resolve.unknown_var", "{ds:?}");
    let hint = ds[0].hint.clone().unwrap_or_default();
    assert!(hint.contains("pred/helper"), "{ds:?}");
}

#[test]
fn the_guard_does_not_depend_on_the_order_rows_are_written_in() {
    let rows = [
        "(requires nonzero (fn (a b) (not (eq b 0))))",
        "(requires nonneg (fn (a b) (>= a 0)))",
    ];
    let prop = "(prop p (fn (a b) (<= (quot a b) a)))";
    let mut members = Vec::new();
    for (x, y) in [(0, 1), (1, 0)] {
        let mut c = cb();
        c.define(QUOT).unwrap();
        c.define(&format!(
            "(spec quot : (-> Int Int Int) {} {prop} {})",
            rows[x], rows[y]
        ))
        .unwrap();
        members.push(member(&c, "quot/p"));
    }
    assert_eq!(members[0], members[1]);
    // Both rows guard it: not the one-row or the unguarded member.
    for spec in [
        format!("(spec quot : (-> Int Int Int) {} {prop})", rows[0]),
        format!("(spec quot : (-> Int Int Int) {prop})"),
    ] {
        let mut c = cb();
        c.define(QUOT).unwrap();
        c.define(&spec).unwrap();
        assert_ne!(member(&c, "quot/p"), members[0], "{spec}");
    }
}

#[test]
fn a_requires_row_needs_a_spec_with_inputs() {
    let mut c = cb();
    let ds = c
        .define("(spec k : (-> Int) (requires r (fn () true)))")
        .unwrap_err();
    assert_eq!(ds[0].code, "spec.bad_requires", "{ds:?}");
    assert_eq!(
        ds[0].message,
        "a requires row needs a spec with inputs; `k` takes none"
    );
    assert_eq!(ds[0].path.as_deref(), Some("k/r/body"));
    assert_eq!(
        ds[0].hint.as_deref(),
        Some("remove the requires row; a spec with no inputs has nothing to filter")
    );
}
