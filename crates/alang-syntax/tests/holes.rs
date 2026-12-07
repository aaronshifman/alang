use alang_syntax::*;

fn body(src: &str) -> Expr {
    match parse_program(src).unwrap().remove(0) {
        TopLevel::Def(d) => d.body,
        other => panic!("{other:?}"),
    }
}

fn hole(name: Option<&str>, index: u32) -> Expr {
    Expr::Hole(Hole {
        name: name.map(str::to_string),
        index,
    })
}

#[test]
fn anonymous_and_named_holes_parse_and_number_in_preorder() {
    let e = body("(def f (fn (x) (g ? ?acc (h ?))))");
    let Expr::Fn(_, b) = e else { panic!() };
    assert_eq!(
        *b,
        Expr::App(
            Box::new(Expr::Var("g".into())),
            vec![
                hole(None, 1),
                hole(Some("acc"), 2),
                Expr::App(Box::new(Expr::Var("h".into())), vec![hole(None, 3)]),
            ]
        )
    );
}

#[test]
fn numbering_follows_the_printed_order() {
    // ->> expands to (h ? (g ? x)): the expansion's pre-order, which view prints.
    let e = body("(def f (fn (x) (->> x (g ?) (h ?))))");
    let printed = e.to_sexpr().to_string();
    assert_eq!(printed, "(fn (x) (h ? (g ? x)))");
    let labels: Vec<u32> = holes_in(&e).iter().map(|h| h.index).collect();
    assert_eq!(labels, vec![1, 2]);
    let reread = parse_expr(&printed).unwrap();
    assert_eq!(holes_in(&reread), holes_in(&e));
}

#[test]
fn letrec_holes_number_binds_then_body() {
    let src = "(def f (letrec ((g (fn (x) ?a)) (h (fn (y) ?))) (g ?)))";
    let e = body(src);
    let labels: Vec<String> = holes_in(&e).iter().map(|h| h.label()).collect();
    assert_eq!(labels, vec!["?a", "?2", "?3"]);
    let printed = e.to_sexpr().to_string();
    let spans = hole_spans(&printed).unwrap();
    let texts: Vec<&str> = spans.iter().map(|s| &printed[s.start..s.end]).collect();
    assert_eq!(texts, vec!["?a", "?", "?"]);
}

#[test]
fn hole_spans_are_in_text_order() {
    let src = "(def f (fn (x) (+ ?a #f\"{?}\" ; ?no\n \"?str\" ?a)))";
    let spans = hole_spans(src).unwrap();
    let texts: Vec<&str> = spans.iter().map(|s| &src[s.start..s.end]).collect();
    assert_eq!(texts, vec!["?a", "?", "?a"]);
    assert_eq!((spans[2].line, spans[2].column), (2, 9));
}

#[test]
fn bad_hole_names_are_refused() {
    for src in [
        "(def f ?1)",
        "(def f ?Foo)",
        "(def f ?a.b)",
        "(def f ??)",
        "(def f ?do)",
    ] {
        let errs = parse_program(src).unwrap_err();
        assert_eq!(errs[0].code, "parse.bad_hole", "{src}");
    }
}

#[test]
fn question_mark_names_cannot_be_bound() {
    for (src, code) in [
        ("(def ?f 1)", "parse.bad_name"),
        ("(def f (fn (?x) 1))", "parse.bad_param"),
        ("(def f (let ((?x 1)) 2))", "parse.bad_form"),
        ("(def f (match 1 (?x 2)))", "parse.bad_pattern"),
        ("(def f (letrec ((?g (fn (x) x))) 1))", "parse.bad_letrec"),
        ("(def f (handle 1 (op (?x k) 2)))", "parse.bad_form"),
        ("(def f (handle 1 (return (?x) 2)))", "parse.bad_form"),
    ] {
        let errs = parse_program(src).unwrap_err();
        assert_eq!(errs[0].code, code, "{src}");
        assert!(
            !errs[0].message.contains("keyword"),
            "{src}: {}",
            errs[0].message
        );
    }
    // A name that only contains `?` is still fine.
    assert!(parse_program("(def sorted? (fn (xs) true))").is_ok());
}

/// A name with any segment starting with `?` can't be bound either: `view` would print it short
/// in its namespace (`?q` for `geo.?q`), and the text would re-read as a hole.
#[test]
fn names_with_a_question_mark_segment_cannot_be_bound() {
    for src in [
        "(def geo.?q 1)",
        "(def a.?b.c 1)",
        "(law geo.?l (fn (x) true))",
        "(spec geo.?q : Int (prop p (fn () true)))",
        "(data geo.?x.Shape (geo.?x.Circle Int))",
        "(data Shape (geo.?c.Circle Int))",
        "(effect geo.?x.E (op : (-> Int Int)))",
        "(effect E (geo.?op : (-> Int Int)))",
    ] {
        let errs = parse_batch(src).unwrap_err();
        assert_eq!(errs[0].code, "parse.bad_name", "{src}: {errs:?}");
        assert!(
            errs[0].hint.as_deref().unwrap_or("").contains('?'),
            "{src}: {errs:?}"
        );
    }
    for src in ["(namespace geo.?x)\n(def f 1)", "(use a.?b)\n(def f 1)"] {
        let errs = parse_batch(src).unwrap_err();
        assert_eq!(errs[0].code, "parse.bad_name", "{src}: {errs:?}");
    }
    // As a reference it is no name and no hole.
    let errs = parse_program("(def f (fn (x) geo.?q))").unwrap_err();
    assert_eq!(errs[0].code, "parse.bad_hole", "{errs:?}");
    // Names merely containing `?` are fine.
    assert!(parse_program("(def geo.sorted? 1) (def a?.b 2)").is_ok());
}

#[test]
fn holes_are_refused_in_specs_and_laws() {
    for src in [
        "(spec f : (-> Int Int) (prop p (fn (x) ?)))",
        "(spec f : (-> Int Int) (requires r (fn (x) ?)))",
        "(law l (fn (x) ?))",
    ] {
        let errs = parse_forms(src).unwrap_err();
        assert_eq!(errs[0].code, "parse.misplaced_hole", "{src}");
    }
}

#[test]
fn holes_print_back() {
    let e = body("(def f (fn (x) (+ ?n ?)))");
    assert_eq!(e.to_sexpr().to_string(), "(fn (x) (+ ?n ?))");
}
