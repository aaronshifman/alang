#![allow(clippy::result_large_err)]

use alang_syntax::{Diagnostic, RefinesDecl, read_all, refines_from};

fn parse(src: &str) -> Result<RefinesDecl, Diagnostic> {
    let s = read_all(src).unwrap();
    refines_from(&s[0], 0)
}

#[test]
fn the_plain_form_parses_and_prints_back() {
    let src = "(refines sort-agrees fast-sort insertion-sort)";
    let r = parse(src).unwrap();
    assert_eq!(
        r,
        RefinesDecl {
            name: "sort-agrees".into(),
            imp: "fast-sort".into(),
            model: "insertion-sort".into(),
            via: None,
            when: None,
        }
    );
    assert_eq!(r.to_sexpr().to_string(), src);
}

#[test]
fn via_and_when_parse_and_print_back() {
    for src in [
        "(refines m tree-insert assoc-insert via tree->assoc)",
        "(refines m tree-insert assoc-insert via tree->assoc when tree-valid?)",
    ] {
        let r = parse(src).unwrap();
        assert_eq!(r.to_sexpr().to_string(), src);
        assert_eq!(parse(&r.to_sexpr().to_string()).unwrap(), r);
    }
    let r = parse("(refines m f g via a when i)").unwrap();
    assert_eq!(
        (r.via.as_deref(), r.when.as_deref()),
        (Some("a"), Some("i"))
    );
}

#[test]
fn when_without_via_is_refused() {
    let d = parse("(refines m f g when ok?)").unwrap_err();
    assert_eq!(d.code, "refines.when_without_via");
    assert_eq!(d.path.as_deref(), Some("form[0]"));
}

#[test]
fn malformed_forms_are_bad_forms() {
    for src in [
        "(refines)",
        "(refines m)",
        "(refines m f)",
        "(refines m f g h)",
        "(refines m f g via)",
        "(refines m f g via a via b)",
        "(refines m f g when i via a)",
        "(refines m f g via a when i when j)",
        "(refines m f g via a when)",
        "(refines m f g with a)",
        "(refines m (f) g)",
        "(refines m f g via (a))",
    ] {
        assert_eq!(parse(src).unwrap_err().code, "parse.bad_form", "{src}");
    }
}

#[test]
fn names_are_checked() {
    assert_eq!(parse("(refines M f g)").unwrap_err().code, "parse.bad_name");
    assert_eq!(parse("(refines m F g)").unwrap_err().code, "parse.bad_name");
    assert_eq!(
        parse("(refines m f fn)").unwrap_err().code,
        "parse.reserved_word"
    );
    assert_eq!(
        parse("(refines m f g via A)").unwrap_err().code,
        "parse.bad_name"
    );
    assert_eq!(
        parse("(refines m f g via a when I)").unwrap_err().code,
        "parse.bad_name"
    );
}

#[test]
fn refines_is_a_top_level_form() {
    use alang_syntax::{Form, parse_forms};
    let src = "(refines m f g via a when i)";
    let forms = parse_forms(src).unwrap();
    assert!(matches!(&forms[0], Form::Refines(r) if r.imp == "f"));
    assert_eq!(forms[0].name(), "m");
    assert_eq!(forms[0].to_sexpr().to_string(), src);
}
