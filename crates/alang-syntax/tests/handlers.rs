use alang_syntax::*;

fn round_trip(src: &str) {
    let forms = parse_forms(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    let printed: Vec<String> = forms.iter().map(|f| f.to_sexpr().to_string()).collect();
    assert_eq!(printed.join("\n"), src);
}

#[test]
fn effect_declarations_parse_and_print() {
    round_trip("(effect Ask (ask : (-> Int)))");
    round_trip("(effect (State s) (get : (-> s)) (put : (-> s Unit)))");
    let forms = parse_forms("(effect (State s) (get : (-> s)) (put : (-> s Unit)))").unwrap();
    let Form::Top(TopLevel::Effect(e)) = &forms[0] else {
        panic!("{forms:?}")
    };
    assert_eq!(e.name, "State");
    assert_eq!(e.params, vec!["s".to_string()]);
    assert_eq!(
        e.ops.iter().map(|o| o.name.as_str()).collect::<Vec<_>>(),
        ["get", "put"]
    );
}

#[test]
fn handle_parses_and_prints() {
    round_trip("(def run (fn (n) (handle (twice) (ask (k) (k n)))))");
    round_trip(
        "(def run (fn (s) (handle (go) (get (k) (k s)) (put (v k) (k unit)) (return (x) (Pair x s)))))",
    );
    let e = parse_expr("(handle (go) (put (v k) (k unit)) (return (x) x))").unwrap();
    let Expr::Handle(h) = e else { panic!() };
    assert_eq!(h.clauses[0].op, "put");
    assert_eq!(h.clauses[0].params, vec!["v".to_string()]);
    assert_eq!(h.clauses[0].resume, "k");
    assert_eq!(h.ret.as_ref().unwrap().param, "x");
}

#[test]
fn rows_take_user_labels_and_types_take_row_arguments() {
    round_trip("(def f : (-> Int (! [io (State Int) Log | e] Int)) (fn (x) x))");
    round_trip("(data (Handler e) (H (-> Int (! e Int))))");
    round_trip("(def h : (Handler [(State Int)]) (H (fn (x) x)))");
    let t = parse_type("(-> Int (! [io (State Int) | e] Int))").unwrap();
    let Type::Fun(_, r) = t else { panic!() };
    let Type::Eff(row, _) = *r else { panic!() };
    assert_eq!(
        row.labels,
        vec![
            EffLabel::Builtin("io".into()),
            EffLabel::User("State".into(), vec![Type::Con("Int".into(), vec![])]),
        ]
    );
    assert_eq!(row.tail.as_deref(), Some("e"));
}

#[test]
fn malformed_handlers_are_reported_where_they_are_written() {
    let code = |src: &str| parse_forms(src).unwrap_err()[0].code.clone();
    assert_eq!(code("(effect (State s) (get (-> s)))"), "parse.bad_form");
    assert_eq!(
        code("(effect State (get : (forall (a) (-> a))))"),
        "parse.bad_form"
    );
    assert_eq!(code("(effect State (return : (-> Int)))"), "parse.bad_name");
    assert_eq!(code("(effect state (get : (-> Int)))"), "parse.bad_name");
    assert_eq!(code("(def f (handle 1 (ask () 1)))"), "parse.bad_form"); // a clause needs its resumption
    assert_eq!(
        code("(def f (handle 1 (return (x) x) (ask (k) 1)))"),
        "parse.bad_form"
    ); // return goes last
    assert_eq!(
        code("(def f (handle 1 (return (x y) x)))"),
        "parse.bad_form"
    );
    assert_eq!(code("(def handle 1)"), "parse.reserved_word");
    let d = &parse_forms("(def f (handle 1 (ask () 1)))").unwrap_err()[0];
    assert_eq!(d.path.as_deref(), Some("f/body/clause[0]"));
}

#[test]
fn clause_binders_are_distinct_and_paths_name_them() {
    let d = &parse_forms("(def f (handle 1 (put (v v k) k)))").unwrap_err()[0];
    assert_eq!(d.code, "resolve.duplicate_binding");
    assert_eq!(d.path.as_deref(), Some("f/body/clause[0]/param[1]"));
    // `_` may repeat, as in `fn`.
    parse_forms("(def f (handle 1 (put (_ _ k) k)))").unwrap();
    let d = &parse_forms("(def f (handle 1 (return (x) x) (return (y) y)))").unwrap_err()[0];
    assert_eq!(d.path.as_deref(), Some("f/body/return"));
    let d = &parse_forms("(effect (State s) (get : (-> s)) (put : Int))").unwrap_err()[0];
    assert_eq!(d.code, "parse.bad_form");
    assert_eq!(d.path.as_deref(), Some("State/op[1]"));
}

#[test]
fn a_row_argument_is_a_row_type() {
    let t = parse_type("(Handler [io | e])").unwrap();
    let Type::Con(_, args) = t else { panic!() };
    assert_eq!(
        args,
        vec![Type::Row(EffRow {
            labels: vec![EffLabel::Builtin("io".into())],
            tail: Some("e".into()),
        })]
    );
}

#[test]
fn a_bad_label_argument_is_reported_at_its_label_and_argument() {
    let d = parse_type("(-> Int (! [io (State 1)] Int))").unwrap_err();
    assert_eq!(d.code, "parse.bad_type");
    assert_eq!(d.path.as_deref(), Some("type/result/row/label[1]/arg[0]"));
}

#[test]
fn a_handle_without_clauses_and_an_effect_without_operations_round_trip() {
    // Both are the checker's to refuse (`type.handler_ops`).
    round_trip("(def f (handle b))");
    round_trip("(effect E)");
}

#[test]
fn malformed_return_clauses_and_keyword_binders() {
    for src in [
        "(def f (handle 1 (return x x)))",
        "(def f (handle 1 (return (x))))",
        "(def f (handle 1 (return (1) x)))",
    ] {
        let d = &parse_forms(src).unwrap_err()[0];
        assert_eq!(d.code, "parse.bad_form", "{src}");
        assert_eq!(d.path.as_deref(), Some("f/body/return"), "{src}");
    }
    let d = &parse_forms("(def f (handle 1 (put (if k) k)))").unwrap_err()[0];
    assert_eq!(d.code, "parse.reserved_word");
    assert_eq!(d.path.as_deref(), Some("f/body/clause[0]/param[0]"));
    let d = &parse_forms("(def f (handle 1 (return (handle) 1)))").unwrap_err()[0];
    assert_eq!(d.code, "parse.reserved_word");
    assert_eq!(d.path.as_deref(), Some("f/body/return/param[0]"));
}

/// Every place that binds or names something reports a keyword as `parse.reserved_word`, at the
/// keyword: an image made before `effect` and `handle` were reserved fails to migrate with that
/// one code.
#[test]
fn a_keyword_anywhere_a_name_is_bound_is_a_reserved_word() {
    for (src, path) in [
        ("(def f (fn (handle) handle))", "f/body/param[0]"),
        ("(def f (fn (x effect) x))", "f/body/param[1]"),
        ("(def f (let ((effect 1)) 2))", "f/body/bind[0]"),
        ("(def f (let ((x 1) (handle 2)) x))", "f/body/bind[1]"),
        (
            "(def f (fn (x) (match x (handle 1))))",
            "f/body/fn-body/arm[0]/pat",
        ),
        ("(law handle (fn (n) (eq n n)))", "form[0]"),
        (
            "(law l (fn (handle) (eq handle handle)))",
            "l/body/param[0]",
        ),
        ("(spec handle : Int (prop p (fn (n) true)))", "form[0]"),
        ("(spec f : Int (prop effect (fn (n) true)))", "f/prop[0]"),
        ("(assume-total handle)", "form[0]"),
        ("(refines r handle g)", "form[0]"),
        (
            "(def f : (forall (effect) (-> effect effect)) (fn (x) x))",
            "f/type/var[0]",
        ),
        ("(data (T handle) (MkT Int))", "T/param[0]"),
        ("(def f : (-> Int handle) (fn (x) x))", "f/type/result"),
        (
            "(def f : (-> Int (! [io | handle] Int)) (fn (x) x))",
            "f/type/result/row",
        ),
        ("(effect E (handle : (-> Int)))", "E/op[0]"),
        ("(def f (handle 1 (effect (k) 1)))", "f/body/clause[0]"),
    ] {
        let d = &parse_forms(src).unwrap_err()[0];
        assert_eq!(d.code, "parse.reserved_word", "{src}: {d:?}");
        assert!(
            d.message.contains("`handle`") || d.message.contains("`effect`"),
            "{src}: {d:?}"
        );
        assert_eq!(d.path.as_deref(), Some(path), "{src}: {d:?}");
    }
    // `_` stays a binder where it was one.
    parse_forms("(def f (fn (_) (let ((_ 1)) 2)))").unwrap();
}

/// DX1 §2 (OPEN-6): the message names what is wrong, not just "malformed".
#[test]
fn handler_clause_errors_name_the_problem() {
    let handle_shape = "(handle BODY (OP (ARG ... resume) EXPR) ... [(return (x) EXPR)])";
    let d = &parse_forms("(def f (handle 1 (return (x) x) (ask (k) 1)))").unwrap_err()[0];
    assert_eq!(d.code, "parse.bad_form");
    assert_eq!(d.message, "`return` must be the last clause of a `handle`");
    assert_eq!(d.expected.as_deref(), Some(handle_shape));
    assert_eq!(d.path.as_deref(), Some("f/body/return"));
    let d = &parse_forms("(def f (handle 1 (return (x) x) (return (y) y)))").unwrap_err()[0];
    assert_eq!(d.message, "a `handle` has at most one `return` clause");
    assert_eq!(d.path.as_deref(), Some("f/body/return"));
    // A pattern-style clause, as other languages' handlers look.
    let d = &parse_forms("(def f (handle 1 ((ask n k) (k n))))").unwrap_err()[0];
    assert_eq!(d.code, "parse.bad_form");
    assert_eq!(d.message, "malformed `handle`");
    assert_eq!(d.path.as_deref(), Some("f/body/clause[0]"));
    assert_eq!(
        d.hint.as_deref(),
        Some("write (ask (n k) BODY), not ((ask n k) BODY)")
    );
    // Other malformed clauses get no such hint.
    let d = &parse_forms("(def f (handle 1 (ask () 1)))").unwrap_err()[0];
    assert!(d.hint.is_none(), "{d:?}");
}
