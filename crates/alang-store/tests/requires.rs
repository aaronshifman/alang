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
