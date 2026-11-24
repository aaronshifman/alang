use alang_syntax::{Form, parse_forms, parse_program, prop_name};

const SPEC: &str = "(spec sort : (-> (List Int) (List Int)) \
    (prop sorted (fn (xs) (sorted? (sort xs)))) \
    (prop perm (fn (xs) (perm? xs (sort xs)))))";

#[test]
fn a_spec_parses_and_prints_back() {
    let forms = parse_forms(SPEC).unwrap();
    let [Form::Spec(s)] = forms.as_slice() else {
        panic!("{forms:?}")
    };
    assert_eq!(s.name, "sort");
    let names: Vec<&str> = s.props.iter().map(|p| p.name.as_str()).collect();
    assert_eq!(names, ["sorted", "perm"]);
    let printed = forms[0].to_sexpr().to_string();
    assert_eq!(parse_forms(&printed).unwrap(), forms);
    assert_eq!(forms[0].name(), "sort");
}

#[test]
fn a_law_parses_and_prints_back() {
    let src = "(law rev-twice (fn (xs) (eq (rev (rev xs)) xs)))";
    let forms = parse_forms(src).unwrap();
    assert!(matches!(&forms[0], Form::Law(l) if l.name == "rev-twice"));
    assert_eq!(forms[0].to_sexpr().to_string(), src);
}

#[test]
fn code_forms_still_parse() {
    let forms = parse_forms("(def x 1)\n(data B (T) (F))").unwrap();
    assert!(matches!(forms[0], Form::Top(_)));
    assert!(matches!(forms[1], Form::Top(_)));
}

#[test]
fn spec_errors() {
    let code = |src: &str| parse_forms(src).unwrap_err()[0].code.clone();
    assert_eq!(
        code("(spec f : Int (prop p (fn () true)) (prop p (fn () false)))"),
        "resolve.duplicate_prop"
    );
    assert_eq!(
        code("(spec f : Int (prop a/b (fn () true)))"),
        "parse.bad_name"
    );
    assert_eq!(code("(spec f : Int)"), "parse.bad_form");
    assert_eq!(code("(spec f Int (prop p true))"), "parse.bad_form");
    assert_eq!(code("(spec F : Int (prop p true))"), "parse.bad_name");
    assert_eq!(code("(law L true)"), "parse.bad_name");
    assert_eq!(code("(law l)"), "parse.bad_form");
}

#[test]
fn property_paths_are_rooted_at_the_property() {
    let ds = parse_forms("(spec f : Int (prop p (fn (x) Nil)))").unwrap_err();
    assert_eq!(ds[0].code, "parse.bare_constructor");
    assert_eq!(ds[0].path.as_deref(), Some("f/p/body/fn-body"));
    assert_eq!(prop_name("f", "p"), "f/p");
}

#[test]
fn parse_program_rejects_specs() {
    let ds = parse_program(SPEC).unwrap_err();
    assert_eq!(ds[0].code, "parse.bad_toplevel");
}
