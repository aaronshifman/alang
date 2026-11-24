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
