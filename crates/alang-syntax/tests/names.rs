use alang_syntax::*;

#[test]
fn names_split_into_segments() {
    assert_eq!(segments("std.list.map"), vec!["std", "list", "map"]);
    assert_eq!(segments("map"), vec!["map"]);
    // A name with an empty segment is atomic, not namespaced.
    assert_eq!(segments("+."), vec!["+."]);
    assert_eq!(segments("a..b"), vec!["a..b"]);
    assert_eq!(last_segment("std.list.Cons"), "Cons");
    assert_eq!(last_segment("<=."), "<=.");
    assert_eq!(namespace_of("std.list.Cons"), "std.list");
    assert_eq!(namespace_of("Cons"), "");
    assert_eq!(namespace_of("+."), "");
    assert_eq!(qualify("", "map"), "map");
    assert_eq!(qualify("std.list", "map"), "std.list.map");
}

#[test]
fn the_last_segment_decides_the_kind() {
    assert!(is_ctor_name("std.list.Cons"));
    assert!(!is_ctor_name("Std.list.cons"));
    assert!(is_var_name("Std.list.cons"));
    assert!(is_var_name("+."));
    assert!(!is_type_var("std.a"));
    assert!(is_type_var("a"));
    let forms = parse_program(
        "(data (geo.Box a) (geo.MkBox a))\n\
         (def geo.unbox : (forall (a) (-> (geo.Box a) a)) (fn (b) (match b ((geo.MkBox x) x))))",
    )
    .unwrap();
    assert_eq!(forms[0].name(), "geo.Box");
    assert_eq!(forms[1].name(), "geo.unbox");
    assert_eq!(
        parse_type("(std.list.List Int)").unwrap(),
        Type::Con(
            "std.list.List".into(),
            vec![Type::Con("Int".into(), vec![])]
        )
    );
}

#[test]
fn directives_lead_a_batch() {
    let b = parse_batch("(namespace geo)\n(use std.list)\n(use util)\n(def area 1)").unwrap();
    assert_eq!(
        b.directives,
        Directives {
            namespace: Some("geo".into()),
            uses: vec!["std.list".into(), "util".into()],
        }
    );
    assert_eq!(b.forms.len(), 1);
    assert_eq!(
        parse_batch("(def a 1)").unwrap().directives,
        Directives::default()
    );
    let code = |src: &str| parse_batch(src).unwrap_err()[0].code.clone();
    assert_eq!(code("(def a 1)\n(use x)"), "parse.misplaced_directive");
    assert_eq!(
        code("(namespace a)\n(namespace b)\n(def x 1)"),
        "parse.duplicate_namespace"
    );
    assert_eq!(code("(use)"), "parse.bad_form");
    // Stored sources never have directives.
    assert_eq!(
        parse_program("(use x)").unwrap_err()[0].code,
        "parse.bad_toplevel"
    );
}

#[test]
fn eval_sources_may_start_with_directives() {
    let (d, e) = parse_eval("(use geo) (area 1)").unwrap();
    assert_eq!(d.uses, vec!["geo".to_string()]);
    assert_eq!(e, parse_expr("(area 1)").unwrap());
    // On its own, `(use x)` is an ordinary call.
    let (d, e) = parse_eval("(use x)").unwrap();
    assert_eq!(d, Directives::default());
    assert_eq!(e, parse_expr("(use x)").unwrap());
    assert_eq!(
        parse_eval("(use geo) 1 2").unwrap_err().code,
        "parse.expected_one_expr"
    );
}
