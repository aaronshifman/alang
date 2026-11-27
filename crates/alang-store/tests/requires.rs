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
        !hint.contains("f/") && !hint.contains("#requires"),
        "{ds:?}"
    );
    assert!(!ds[0].message.contains("#requires"), "{ds:?}");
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
