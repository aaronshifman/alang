//! V8 syntax: `(law …)` rows in `effect`, the stored `(effect-law …)` row, and `(conforms …)`.

use alang_syntax::{Form, TopLevel, parse_forms, split_effect_laws};

fn one(src: &str) -> Form {
    let mut fs = parse_forms(src).unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(fs.len(), 1);
    fs.remove(0)
}

fn round_trip(src: &str) {
    let f = one(src);
    assert_eq!(f.to_sexpr().to_string(), src);
}

#[test]
fn an_effect_takes_law_rows_after_its_operations() {
    let src = "(effect Store (put : (-> Int Int Unit)) (get : (-> Int (Option Int))) \
               (law put-get (fn (k v) (do (put k v) (eq (get k) (Some v))))))";
    let Form::Top(TopLevel::Effect(e)) = one(src) else {
        panic!()
    };
    assert_eq!(e.ops.len(), 2);
    assert_eq!(e.laws.len(), 1);
    assert_eq!(e.laws[0].name, "put-get");
    round_trip(src);
}

#[test]
fn an_operation_may_still_be_named_law() {
    let Form::Top(TopLevel::Effect(e)) = one("(effect L (law : (-> Int Unit)))") else {
        panic!()
    };
    assert_eq!(e.ops[0].name, "law");
    assert!(e.laws.is_empty());
}

#[test]
fn law_rows_are_checked() {
    let code = |src: &str| parse_forms(src).unwrap_err()[0].code.clone();
    // duplicate law names
    assert_eq!(
        code("(effect A (a : (-> Int)) (law x (fn () true)) (law x (fn () true)))"),
        "resolve.duplicate_prop"
    );
    // a law name with a slash, a keyword, a constructor name
    assert_eq!(
        code("(effect A (a : (-> Int)) (law x/y (fn () true)))"),
        "parse.bad_name"
    );
    assert_eq!(
        code("(effect A (a : (-> Int)) (law do (fn () true)))"),
        "parse.reserved_word"
    );
    assert_eq!(
        code("(effect A (a : (-> Int)) (law X (fn () true)))"),
        "parse.bad_name"
    );
    // wrong arity
    assert_eq!(code("(effect A (a : (-> Int)) (law x))"), "parse.bad_form");
}

#[test]
fn a_law_body_path_is_its_row() {
    let e = parse_forms("(effect A (a : (-> Int)) (law x (fn () (if))))").unwrap_err();
    assert!(
        e[0].path.as_deref().unwrap().starts_with("A/x/body"),
        "{e:?}"
    );
}

#[test]
fn effect_law_and_conforms_round_trip() {
    round_trip("(effect-law Store put-get (fn (k v) (eq (get k) (Some v))))");
    round_trip("(conforms with-memory-store Store)");
    round_trip("(conforms with-memory-store Store put-get)");
    let Form::Conforms(c) = one("(conforms h E)") else {
        panic!()
    };
    assert_eq!(
        (c.handler.as_str(), c.effect.as_str(), c.law.as_deref()),
        ("h", "E", None)
    );
}

#[test]
fn conforms_is_checked() {
    let code = |src: &str| parse_forms(src).unwrap_err()[0].code.clone();
    assert_eq!(code("(conforms h)"), "parse.bad_form");
    assert_eq!(code("(conforms H E)"), "parse.bad_name"); // the handler is a term name
    assert_eq!(code("(conforms h e)"), "parse.bad_name"); // the effect is a type-level name
    assert_eq!(code("(conforms h E l extra)"), "parse.bad_form");
}

#[test]
fn split_moves_laws_out_of_their_effect() {
    let fs = parse_forms(
        "(effect A (a : (-> Int)) (law one (fn () (eq (a) (a)))) (law two (fn () true)))\n(def f 1)",
    )
    .unwrap();
    let fs = split_effect_laws(fs);
    let shown: Vec<String> = fs.iter().map(|f| f.to_sexpr().to_string()).collect();
    assert_eq!(
        shown,
        [
            "(effect A (a : (-> Int)))",
            "(effect-law A one (fn () (eq (a) (a))))",
            "(effect-law A two (fn () true))",
            "(def f 1)",
        ]
    );
}
