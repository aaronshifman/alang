#![allow(clippy::result_large_err)]

use alang_syntax::Type as SType;
use alang_syntax::{AstPath, parse_program, parse_type};
use alang_types::*;

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

fn run(src: &str) -> Result<Checked, Vec<(String, String)>> {
    check_program(&Env::new(), &parse_program(src).unwrap()).map_err(|ds| {
        let mut v: Vec<(String, String)> = ds
            .into_iter()
            .map(|d| (d.code, d.path.unwrap_or_default()))
            .collect();
        v.sort();
        v
    })
}

fn types(src: &str) -> Vec<(String, String)> {
    run(src)
        .unwrap_or_else(|e| panic!("{src}: {e:?}"))
        .defs
        .iter()
        .map(|d| (d.name.clone(), type_text(&d.scheme.to_surface())))
        .collect()
}

fn errors(src: &str) -> Vec<(String, String)> {
    run(src)
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
}

fn pairs(v: &[(&str, &str)]) -> Vec<(String, String)> {
    v.iter()
        .map(|(a, b)| (a.to_string(), b.to_string()))
        .collect()
}

#[test]
fn row_annotations_check_and_print() {
    assert_eq!(
        types(
            "(def f : (-> Int (! [] Int)) (fn (x) x))\n\
             (def g : (-> Int (! [io] Int)) (fn (x) x))\n\
             (def h : (forall (e) (-> (-> Int (! e Int)) (! e Int))) (fn (k) (k 1)))"
        ),
        pairs(&[
            ("f", "(-> Int Int)"),
            ("g", "(-> Int (! [io] Int))"),
            ("h", "(forall (e) (-> (-> Int (! e Int)) (! e Int)))"),
        ])
    );
}

#[test]
fn malformed_row_annotations_are_reported_where_they_are_written() {
    assert_eq!(
        errors("(def f : (forall (e) (-> e (! e Int))) (fn (x) 1))"),
        pairs(&[("type.kind_mismatch", "f/type/var[0]")])
    );
    assert_eq!(
        errors("(def f : (-> Int (! [pure] Int)) (fn (x) x))"),
        pairs(&[("type.unknown_effect", "f/type/result/row")])
    );
    assert_eq!(
        errors("(def f : (-> Int (! e Int)) (fn (x) x))"),
        pairs(&[("type.unbound_type_var", "f/type/result/row")])
    );
    assert_eq!(
        errors("(def f : (forall (e) (-> Int Int)) (fn (x) x))"),
        pairs(&[("type.unused_type_var", "f/type/var[0]")])
    );
    assert_eq!(
        errors("(def f : (Option (! [] Int)) (None))"),
        pairs(&[("type.misplaced_effect", "f/type/arg[0]")])
    );
    assert_eq!(
        errors("(def x : (forall (e) (-> Int (! e Int))) ((fn (z) z) (fn (y) y)))"),
        pairs(&[("type.value_restriction", "x/type")])
    );
}

#[test]
fn exact_printing_round_trips_through_annotations() {
    let src = format!(
        "{LIST}(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))\n\
         (def k : (-> Int (! [io] (-> Int (! [] Int)))) (fn (x y) y))\n\
         (def id (fn (x) x))"
    );
    let checked = run(&src).unwrap();
    for d in &checked.defs {
        let text = type_text(&d.scheme.to_surface_exact());
        let back = annotation_scheme(
            &checked.env,
            &parse_type(&text).unwrap(),
            &AstPath::root("t"),
        )
        .unwrap();
        assert_eq!(back.ty, d.scheme.ty, "{text}");
        assert_eq!(
            (back.rows, back.vars.len()),
            (d.scheme.rows, d.scheme.vars.len()),
            "{text}"
        );
    }
}

#[test]
fn a_hole_in_an_annotation_constrains_nothing() {
    // (-> Int Int) leaves the row open: the definition keeps whatever it infers.
    assert_eq!(
        types("(def f : (-> Int Int) (fn (x) x))"),
        pairs(&[("f", "(-> Int Int)")])
    );
    let checked = run("(def f : (-> Int Int) (fn (x) x))").unwrap();
    assert_eq!(checked.defs[0].scheme.rows, 1, "the hole is quantified");
}

#[test]
fn the_annotations_see_scoped_row_variables() {
    assert_eq!(
        types(
            "(def h : (forall (e) (-> (-> Int (! e Int)) (! e Int))) \
               (fn (k) ((the (-> Int (! e Int)) k) 1)))"
        )
        .len(),
        1
    );
}

/// The labels of every builtin's innermost row, in canonical order (A16).
const BUILTIN_ROWS: &[(&str, &[&str])] = &[
    ("+", &[]),
    ("-", &[]),
    ("*", &[]),
    ("/", &["exn"]),
    ("%", &["exn"]),
    ("<", &[]),
    ("<=", &[]),
    (">", &[]),
    (">=", &[]),
    ("bit-and", &[]),
    ("bit-or", &[]),
    ("bit-xor", &[]),
    ("bit-not", &[]),
    ("bit-count", &[]),
    ("shift-left", &["exn"]),
    ("shift-right", &["exn"]),
    ("shift-right-logical", &["exn"]),
    ("+.", &[]),
    ("-.", &[]),
    ("*.", &[]),
    ("/.", &[]),
    ("<.", &[]),
    ("<=.", &[]),
    (">.", &[]),
    (">=.", &[]),
    ("int->float", &[]),
    ("float->int", &[]),
    ("sqrt", &[]),
    ("floor", &[]),
    ("ceil", &[]),
    ("round", &[]),
    ("trunc", &[]),
    ("exp", &[]),
    ("log", &[]),
    ("log2", &[]),
    ("log10", &[]),
    ("sin", &[]),
    ("cos", &[]),
    ("tan", &[]),
    ("asin", &[]),
    ("acos", &[]),
    ("atan", &[]),
    ("powf", &[]),
    ("atan2", &[]),
    ("is-nan", &[]),
    ("is-infinite", &[]),
    ("is-finite", &[]),
    ("string->float", &[]),
    ("not", &[]),
    ("eq", &[]),
    ("compare", &[]),
    ("hash", &[]),
    ("show", &[]),
    ("string-append", &[]),
    ("string-length", &[]),
    ("string-char-at", &["exn"]),
    ("substring", &["exn"]),
    ("char->int", &[]),
    ("int->char", &["exn"]),
    ("char->string", &[]),
    ("bytes-length", &[]),
    ("bytes-get", &["exn"]),
    ("bytes-slice", &["exn"]),
    ("bytes-append", &[]),
    ("string->bytes", &[]),
    ("bytes->string", &[]),
    ("bytes-from-array", &["st", "exn"]),
    ("bytes-to-array", &["st"]),
    ("array-new", &["st", "exn"]),
    ("array-length", &["st"]),
    ("array-get", &["st", "exn"]),
    ("array-set!", &["st", "exn"]),
    ("array-push!", &["st"]),
    ("ref", &["st"]),
    ("ref-get", &["st"]),
    ("ref-set!", &["st"]),
    ("print", &["io", "exn"]),
    ("println", &["io", "exn"]),
    ("eprint", &["io", "exn"]),
    ("eprintln", &["io", "exn"]),
    ("read-line", &["io", "exn"]),
    ("read-file", &["io", "exn"]),
    ("write-file", &["io", "exn"]),
    ("read-file-bytes", &["io", "exn"]),
    ("write-file-bytes", &["io", "exn"]),
    ("append-file", &["io", "exn"]),
    ("list-dir", &["io", "exn"]),
    ("file-info", &["io", "exn"]),
    ("real-path", &["io", "exn"]),
    ("args", &["io"]),
    ("env-var", &["io", "exn"]),
    ("cwd", &["io", "exn"]),
    ("sleep", &["exn", "async"]),
    ("now-ms", &["async"]),
    ("wall-ms", &["io"]),
    ("random-seed", &["io"]),
    ("net-resolve", &["io", "exn"]),
    ("tcp-connect", &["io", "exn"]),
    ("tcp-listen", &["io", "exn"]),
    ("tcp-accept", &["io", "exn"]),
    ("tcp-read", &["io", "exn"]),
    ("tcp-write", &["io", "exn"]),
    ("tcp-shutdown", &["io", "exn"]),
    ("tcp-close", &["io"]),
    ("listener-close", &["io"]),
    ("conn-addrs", &["io"]),
    ("listener-addr", &["io"]),
    ("tls-connect", &["io", "exn"]),
    ("tls-read", &["io", "exn"]),
    ("tls-write", &["io", "exn"]),
    ("tls-close", &["io"]),
    ("tls-info", &["io"]),
    ("exit", &["io"]),
    ("panic", &["exn"]),
    ("scope", &["exn", "async"]),
    ("spawn", &["exn", "async"]),
    ("await", &["exn", "async"]),
    ("cancel", &["exn", "async"]),
    ("timeout", &["exn", "async"]),
    ("race", &["exn", "async"]),
    ("yield", &["exn", "async"]),
    ("chan", &["exn", "async"]),
    ("send", &["exn", "async"]),
    ("recv", &["exn", "async"]),
    ("close", &["exn", "async"]),
    ("mutex", &["async"]),
    ("with-mutex", &["exn", "async"]),
    ("catch-fault", &[]),
    ("within", &["exn", "async"]),
];

#[test]
fn every_builtin_has_an_explicit_row() {
    assert_eq!(BUILTIN_ROWS.len(), BUILTINS.len());
    for (name, src) in BUILTINS {
        let (_, want) = BUILTIN_ROWS
            .iter()
            .find(|(n, _)| n == name)
            .unwrap_or_else(|| panic!("no expected row for `{name}`"));
        let mut t = parse_type(src).unwrap();
        while let SType::Forall(_, b) = t {
            t = *b;
        }
        let SType::Fun(_, res) = t else {
            panic!("`{name}` is not a function")
        };
        let SType::Eff(row, _) = *res else {
            panic!("`{name}` has no explicit row")
        };
        let names: Vec<&str> = row.labels.iter().map(|l| l.name()).collect();
        assert_eq!(names, *want, "{name}");
    }
}

#[test]
fn conn_and_listener_are_opaque_and_sendable() {
    for src in [
        "(def f : (-> Conn Bool) (fn (c) (eq c c)))",
        "(def g : (-> Listener String) (fn (l) (show l)))",
    ] {
        let errs = run(src).unwrap_err();
        assert_eq!(errs[0].0, "type.not_first_order", "{src}: {errs:?}");
    }
    types("(def f (fn (s c) (spawn (fn () (tcp-close c)) s)))");
}

#[test]
fn tls_conn_is_opaque_and_sendable() {
    for src in [
        "(def f : (-> TlsConn Bool) (fn (c) (eq c c)))",
        "(def g : (-> TlsConn String) (fn (t) (show t)))",
    ] {
        let errs = run(src).unwrap_err();
        assert_eq!(errs[0].0, "type.not_first_order", "{src}: {errs:?}");
    }
    types("(def f (fn (s t) (spawn (fn () (tls-close t)) s)))");
}

#[test]
fn effects_are_inferred_from_the_builtins_a_function_calls() {
    assert_eq!(
        types(
            "(def inc (fn (x) (+ x 1)))\n\
             (def say (fn (s) (println s)))\n\
             (def cell (fn (x) (ref-get (ref x))))\n\
             (def half (fn (x) (/ x 2)))\n\
             (def clock (fn () (now-ms)))\n\
             (def go (fn () (scope (fn (s) (await (spawn (fn () (println \"x\")) s))))))"
        ),
        pairs(&[
            ("inc", "(-> Int Int)"),
            ("say", "(-> String (! [io exn] Unit))"),
            ("cell", "(forall (a) (-> a (! [st div] a)))"),
            ("half", "(-> Int (! [exn] Int))"),
            ("clock", "(-> Unit (! [async] Int))"),
            ("go", "(-> Unit (! [io exn async] Unit))"),
        ])
    );
}

#[test]
fn higher_order_functions_are_effect_polymorphic() {
    let src = format!(
        "{LIST}(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (Cons (f x) (map f r))))))\n\
         (def shout (fn (xs) (map println xs)))\n\
         (def bump (fn (xs) (map (fn (x) (+ x 1)) xs)))"
    );
    assert_eq!(
        types(&src),
        pairs(&[
            (
                "map",
                "(forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b))))"
            ),
            ("shout", "(-> (List String) (! [io exn] (List Unit)))"),
            ("bump", "(-> (List Int) (List Int))"),
        ])
    );
}

#[test]
fn a_closed_row_too_small_for_the_body_is_an_effect_mismatch() {
    assert_eq!(
        errors("(def f : (-> String (! [] Unit)) (fn (s) (println s)))"),
        pairs(&[("type.effect_mismatch", "f/body/fn-body")])
    );
    // Without `!`, the annotation constrains nothing.
    assert_eq!(
        types("(def f : (-> String Unit) (fn (s) (println s)))"),
        pairs(&[("f", "(-> String (! [io exn] Unit))")])
    );
}

#[test]
fn a_closed_row_is_opened_where_its_function_is_used() {
    assert_eq!(
        types(
            "(def bye : (-> Int (! [io] Unit)) (fn (n) (exit n)))\n\
             (def g (fn (n) (let ((u (bye n))) (ref 1))))"
        ),
        pairs(&[
            ("bye", "(-> Int (! [io] Unit))"),
            ("g", "(-> Int (! [io st] (Ref Int)))"),
        ])
    );
}

#[test]
fn a_non_value_s_evaluation_effects_belong_to_its_references() {
    let checked =
        run("(def counter (ref 0))\n(def bump (fn () (ref-set! 1 counter)))\n(def five 5)")
            .unwrap();
    let get = |n: &str| checked.defs.iter().find(|d| d.name == n).unwrap();
    assert_eq!(get("counter").effects, Labels::ST);
    assert_eq!(get("five").effects, Labels::EMPTY);
    assert_eq!(
        type_text(&get("bump").scheme.to_surface()),
        "(-> Unit (! [st] Unit))"
    );
    assert_eq!(checked.env.effects.get("counter"), Some(&Labels::ST));
}

#[test]
fn free_rows_of_a_non_value_are_closed_not_an_error() {
    assert_eq!(
        types("(def inc2 ((fn (f) f) (fn (x) (+ x 1))))"),
        pairs(&[("inc2", "(-> Int Int)")])
    );
}

#[test]
fn functions_in_data_fields_have_every_effect_unless_annotated() {
    assert_eq!(
        types(
            "(data Cb (Cb (-> Int Unit)))\n(data Pure (Pure (-> Int (! [] Int))))\n\
             (def call (fn (c) (match c ((Cb f) (f 1)))))\n\
             (def callp (fn (c) (match c ((Pure f) (f 1)))))\n\
             (def mk (fn () (Cb (fn (x) (println \"x\")))))"
        ),
        pairs(&[
            ("call", "(-> Cb (! [io st exn div async] Unit))"),
            ("callp", "(-> Pure Int)"),
            ("mk", "(-> Unit Cb)"),
        ])
    );
}

#[test]
fn rows_can_be_bound_inside_a_gadt_arm() {
    // The GADT floor protects type variables, not rows: dividing inside an arm is fine.
    assert_eq!(
        types(
            "(data (Expr t) (Lit : (-> Int (Expr Int))) (IsZero : (-> (Expr Int) (Expr Bool))))\n\
             (def ev : (forall (t) (-> (Expr t) t)) \
                (fn (e) (match e ((Lit n) (/ n 1)) ((IsZero x) (eq (ev x) 0)))))"
        ),
        pairs(&[("ev", "(forall (t) (-> (Expr t) (! [exn] t)))")])
    );
}

#[test]
fn quoted_code_s_effects_do_not_leak_but_splices_do() {
    assert_eq!(
        types(
            "(def q (fn () (quote (println \"x\"))))\n\
             (def q2 (fn (c) (quote (+ 1 (splice (let ((u (println \"b\"))) c))))))"
        ),
        pairs(&[
            ("q", "(-> Unit (Code Unit))"),
            ("q2", "(-> (Code Int) (! [io exn] (Code Int)))"),
        ])
    );
    let checked =
        run("(def two (quote 2))\n(def four (splice (quote (+ (splice two) (splice two)))))")
            .unwrap();
    let four = checked.defs.iter().find(|d| d.name == "four").unwrap();
    assert_eq!(four.effects, Labels::EXN.union(Labels::DIV));
}

#[test]
fn a_non_value_s_rows_are_closed_before_later_definitions_see_it() {
    // `h`'s free row is closed when its group ends: `g` must not quantify it, and `k`'s call
    // must not give `h` effects.
    assert_eq!(
        types(
            "(def h ((fn (f) f) (fn (x) (+ x 1))))\n\
             (def g (fn (u) h))\n\
             (def k (fn () (let ((u (h 1))) (println \"x\"))))"
        ),
        pairs(&[
            ("h", "(-> Int Int)"),
            ("g", "(forall (a) (-> a Int Int))"),
            ("k", "(-> Unit (! [io exn] Unit))"),
        ])
    );
    let checked = run("(def h ((fn (f) f) (fn (x) (+ x 1))))\n(def g (fn (u) h))").unwrap();
    let h = &checked.defs[0];
    assert_eq!(h.scheme.rows, 0);
    assert_eq!(
        type_text(&h.scheme.to_surface_exact()),
        "(-> Int (! [] Int))"
    );
}

#[test]
fn a_recursive_call_under_an_effectful_higher_order_function_checks() {
    // `node`'s row must equal `[exn async | node's row]`: labels are a set, so it has both.
    // The recursion is on `Int`, under a lambda, so it is not structural: `div` too.
    assert_eq!(
        types(
            "(def node (fn (d) (if (<= d 0) 1 \
               (scope (fn (s) (await (spawn (fn () (node (- d 1))) s)))))))"
        ),
        pairs(&[("node", "(-> Int (! [exn div async] Int))")])
    );
}

#[test]
fn references_within_a_group_carry_a_non_value_s_effects() {
    // A CAF that reaches itself through a thunk (which may not terminate: `div`).
    let checked = run("(def g : Int (scope (fn (s) (await (spawn (fn () g) s)))))").unwrap();
    assert_eq!(
        checked.defs[0].effects,
        Labels::EXN.union(Labels::ASYNC).union(Labels::DIV)
    );
    // A CAF and a function that refers to it.
    let src = "(def table (mk 3))\n\
               (def mk (fn (n) (if (<= n 0) 0 (let ((u (println \"x\"))) table))))";
    assert_eq!(
        types(src),
        pairs(&[("table", "Int"), ("mk", "(-> Int (! [io exn div] Int))")])
    );
    let checked = run(src).unwrap();
    assert_eq!(
        checked.defs[0].effects,
        Labels::IO.union(Labels::EXN).union(Labels::DIV)
    );
    // A function that refers to an effectful CAF of its group can't claim to be pure.
    assert_eq!(
        errors(
            "(def t : Int (let ((u (println \"x\"))) (k 1)))\n\
             (def k : (-> Int (! [] Int)) (fn (n) t))"
        ),
        pairs(&[("type.effect_mismatch", "k/body/fn-body")])
    );
}

#[test]
fn a_caf_s_effects_reach_through_a_value_member_of_its_group() {
    // Forcing `v` forces `x`, which forces `w`, which prints. The group's references to its
    // non-lambda members are never structural, so they all have `div` too (A10).
    let src = "(def w (let ((u (println \"a\"))) (fn (z) (+ z v))))\n\
               (def x w)\n\
               (def v (let ((y x)) 1))\n\
               (def k (fn () v))\n\
               (def kx (fn () x))";
    let ts = types(src);
    let get = |n: &str| ts.iter().find(|(m, _)| m == n).unwrap().1.clone();
    assert_eq!(get("k"), "(-> Unit (! [io exn div] Int))");
    // `w`'s function forces `v` when it is called.
    assert_eq!(
        get("kx"),
        "(-> Unit (! [io exn div] (-> Int (! [io exn div] Int))))"
    );
    let checked = run(src).unwrap();
    let eff = |n: &str| checked.defs.iter().find(|d| d.name == n).unwrap().effects;
    let caf = Labels::IO.union(Labels::EXN).union(Labels::DIV);
    assert_eq!(eff("x"), caf);
    assert_eq!(eff("v"), caf);
}

#[test]
fn a_row_on_a_gadt_constructor_s_own_arrows_is_misplaced() {
    assert_eq!(
        errors("(data (E t) (Lit : (-> Int (! [io] (E Int)))))"),
        pairs(&[("type.misplaced_effect", "E/ctor[0]/sig/result")])
    );
    assert_eq!(
        errors("(data (E t) (Two : (forall (a) (-> a (-> Int (! [] (E Int)))))))"),
        pairs(&[("type.misplaced_effect", "E/ctor[0]/sig/body/result/result")])
    );
    // A field that is itself a function keeps its row (A5).
    assert_eq!(
        types(
            "(data (E t) (Fld : (-> (-> Int (! [] Int)) (E Int))))\n\
             (def call : (-> (E Int) Int) (fn (e) (match e ((Fld f) (f 1)))))"
        ),
        pairs(&[("call", "(-> (E Int) Int)")])
    );
}

#[test]
fn a_call_whose_row_shares_the_context_s_rigid_tail_needs_only_inclusion() {
    // The callee's latent row `e` is part of the context `[io | e]`: the call is allowed
    // without asking `e = [io | e]`.
    assert_eq!(
        types(
            "(def opn : (forall (e) (-> (-> Int (! e Int)) (! [io | e] Int))) (fn (f) (f 1)))\n\
             (def two : (forall (e) (-> (-> Int (! e Int)) (! [io exn | e] Int))) (fn (f) (f 1)))\n\
             (def cell : (forall (e) (-> (Ref (-> Int (! [div | e] Int))) (! [st div | e] Int)))\n\
               (fn (r) ((ref-get r) 1)))"
        ),
        pairs(&[
            (
                "opn",
                "(forall (e) (-> (-> Int (! e Int)) (! [io | e] Int)))"
            ),
            (
                "two",
                "(forall (e) (-> (-> Int (! e Int)) (! [io exn | e] Int)))"
            ),
            (
                "cell",
                "(forall (e) (-> (Ref (-> Int (! [div | e] Int))) (! [st div | e] Int)))"
            ),
        ])
    );
}

#[test]
fn a_call_with_a_label_the_context_lacks_is_still_an_effect_mismatch() {
    assert_eq!(
        errors(
            "(def opn : (forall (e) (-> (-> Int (! [exn | e] Int)) (! [io | e] Int))) (fn (f) (f 1)))"
        ),
        pairs(&[("type.effect_mismatch", "opn/body/fn-body")])
    );
}

#[test]
fn a_function_passed_as_an_argument_keeps_its_row_invariant() {
    // `g`'s row `e` is included in `[io | e]`, but an argument's row is unified, not
    // included: inclusion applies only to the effects of a call.
    assert_eq!(
        errors(
            "(def k : (forall (e) (-> (-> (-> Int (! [io | e] Int)) Int) (-> Int (! e Int)) Int))\n\
               (fn (h g) (h g)))"
        ),
        pairs(&[("type.effect_mismatch", "k/body/fn-body/arg[0]")])
    );
}

fn diagnostics(src: &str) -> Vec<alang_syntax::Diagnostic> {
    check_program(&Env::new(), &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
}

#[test]
fn a_div_mismatch_points_at_assume_total_and_drops_a_lone_tail() {
    let ds = diagnostics(
        "(def down (fn (n) (if (<= n 0) 0 (down (- n 1)))))\n\
         (def g : (-> Int (! [] Int)) (fn (n) (down n)))",
    );
    assert_eq!(ds[0].code, "type.effect_mismatch");
    assert_eq!(
        ds[0].message,
        "this has effects [div], but only [] is allowed here"
    );
    let hint = ds[0].hint.as_deref().unwrap();
    assert!(
        hint.contains("if a top-level definition terminates, `(assume-total NAME)` removes div; define the claim before code that relies on it"),
        "{hint}"
    );
    // Without div, no word about assume-total.
    let ds = diagnostics("(def p : (-> Int (! [] Int)) (fn (n) (let ((u (println \"x\"))) n)))");
    assert_eq!(
        ds[0].message,
        "this has effects [io exn], but only [] is allowed here"
    );
    assert!(!ds[0].hint.as_deref().unwrap().contains("assume-total"));
}

#[test]
fn a_rigid_row_variable_is_still_shown() {
    let ds =
        diagnostics("(def p : (forall (e) (-> (-> Int (! e Int)) (! [] Int))) (fn (f) (f 1)))");
    assert_eq!(ds[0].code, "type.effect_mismatch");
    assert_eq!(
        ds[0].message, "this has effects e, but only [] is allowed here",
        "{ds:?}"
    );
}

#[test]
fn a_mismatch_with_a_non_values_closed_row_says_why_it_was_closed() {
    let ds = diagnostics(
        "(def hh (let ((u 0)) (fn (f) (+ 1 (f u)))))\n\
         (def k (fn (x) (hh (fn (y) (let ((v (println \"x\"))) 1)))))",
    );
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:?}");
    let hint = ds[0].hint.as_deref().unwrap();
    assert!(hint.contains("`hh` is not a syntactic value"), "{hint}");
    assert!(!hint.contains("enclosing annotation"), "{hint}");
}

#[test]
fn a_function_argument_with_too_many_effects_says_so() {
    let ds = diagnostics(
        "(def pure-apply : (-> (-> Int (! [] Int)) Int) (fn (f) (f 1)))\n\
         (def useit : (-> (-> Int (! [io] Int)) Int) (fn (g) (pure-apply g)))",
    );
    assert_eq!(ds[0].path.as_deref(), Some("useit/body/fn-body/arg[0]"));
    assert_eq!(
        ds[0].hint.as_deref(),
        Some("the function passed here may do [io], but the parameter's type allows only []")
    );
}

const INVARIANT: &str = "a row inside a type constructor's argument (Ref, Array, Chan, a data \
                         type…; a function type's row there included) is kept exactly, so these rows must be equal; \
                         a function read out of a Ref or a data value is widened to fit only once \
                         bound to a name";

// A row inside a type constructor's argument is kept exactly: neither more nor fewer effects
// fit, whichever side of the call the mismatch is found on.
#[test]
fn a_row_inside_a_type_argument_must_be_exactly_its_row() {
    for (src, at) in [
        // More effects, stored into the cell: found at the cell.
        (
            "(def g : (-> Int (! [io] Int)) (fn (x) x))\n\
             (def cell : (Ref (-> Int (! [] Int))) (ref (fn (x) 0)))\n\
             (def u (fn () (ref-set! g cell)))",
            "u/body/fn-body/arg[1]",
        ),
        // Fewer effects, read from one cell and stored into another.
        (
            "(def c0 : (Ref (-> Int (! [] Int))) (ref (fn (x) 0)))\n\
             (def cell : (Ref (-> Int (! [io] Int))) (ref (fn (x) 0)))\n\
             (def u (fn () (ref-set! (ref-get c0) cell)))",
            "u/body/fn-body/arg[1]",
        ),
        // A Ref of a function with fewer effects, where one with more is expected.
        (
            "(def c0 : (Ref (-> Int (! [] Int))) (ref (fn (x) 0)))\n\
             (def use : (-> (Ref (-> Int (! [io] Int))) (! [st] Int)) (fn (r) 0))\n\
             (def u (fn () (use c0)))",
            "u/body/fn-body/arg[0]",
        ),
        // Nested: a Ref of a List of functions.
        (
            "(data (List a) (Nil) (Cons a (List a)))\n\
             (def c1 : (Ref (List (-> Int (! [] Int)))) (ref (Nil)))\n\
             (def use : (-> (Ref (List (-> Int (! [io] Int)))) Int) (fn (r) 0))\n\
             (def u (fn () (use c1)))",
            "u/body/fn-body/arg[0]",
        ),
        // A data type's own row parameter: no function type at the mismatch.
        (
            "(data (Box e) (MkBox (-> Int (! e Int))))\n\
             (def b0 : (Box []) (MkBox (fn (x) x)))\n\
             (def use : (-> (Box [io]) Int) (fn (b) 0))\n\
             (def u (fn () (use b0)))",
            "u/body/fn-body/arg[0]",
        ),
    ] {
        let ds = diagnostics(src);
        assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:?}");
        assert_eq!(ds[0].path.as_deref(), Some(at), "{ds:?}");
        assert_eq!(ds[0].hint.as_deref(), Some(INVARIANT), "{src}");
    }
}

// A named function, and one read out of a Ref and bound to a name, is widened to fit a cell with
// more effects (its row is opened where the name is used).
#[test]
fn a_named_function_with_fewer_effects_fits_a_ref() {
    let src = format!(
        "{LIST}(def cell : (Ref (-> (List Int) (! [st div] Int))) (ref (fn (x) 0)))\n\
         (def p : (-> (List Int) Int) (fn (x) 0))\n\
         (def c0 : (Ref (-> (List Int) Int)) (ref p))\n\
         (def u (fn () (ref-set! p cell)))\n\
         (def v (fn () (let ((g (ref-get c0))) (ref-set! g cell))))"
    );
    let ts = types(&src);
    assert_eq!(
        ts[3],
        ("u".to_string(), "(-> Unit (! [st] Unit))".to_string())
    );
    assert_eq!(
        ts[4],
        ("v".to_string(), "(-> Unit (! [st div] Unit))".to_string())
    );
}

const AP: &str = "(def c0 : (Ref (-> Int (! [] Int))) (ref (fn (x) 0)))\n\
                  (def ap : (-> (-> Int (! [io] Int)) (! [io] Int)) (fn (f) (f 1)))\n";

// A function with fewer effects passed straight to a parameter fits (its row is opened where it
// is named), so no hint claims the parameter allows too little.
#[test]
fn a_function_argument_with_fewer_effects_fits_or_is_told_to_be_named() {
    assert_eq!(
        types(
            "(def g : (-> Int (! [] Int)) (fn (x) x))\n\
             (def ap : (-> (-> Int (! [io] Int)) (! [io] Int)) (fn (f) (f 1)))\n\
             (def u (fn () (ap g)))"
        )[2],
        ("u".to_string(), "(-> Unit (! [io] Int))".to_string())
    );
    // One read out of a Ref keeps its row, and is refused; the hint says to name it.
    let ds = diagnostics(&format!("{AP}(def u (fn () (ap (ref-get c0))))"));
    assert_eq!(ds[0].code, "type.effect_mismatch", "{ds:?}");
    assert_eq!(ds[0].message, "expected effects [io], found []");
    assert_eq!(
        ds[0].hint.as_deref(),
        Some(
            "this function's row was fixed where it was made or stored (e.g. read out of a Ref), \
             so it must equal the parameter's [io]; bind it to a name with let and pass the name, \
             which is widened to fit a larger row"
        ),
        "{ds:?}"
    );
    // Bound to a name (and so also wrapped in a lambda over that name), it fits. Wrapping the
    // read itself, (fn (x) ((ref-get c0) x)), would not: the read's [st div] lands in the
    // lambda's row.
    let named = types(&format!(
        "{AP}(def u (fn () (let ((g (ref-get c0))) (ap g))))\n\
         (def v (fn () (let ((g (ref-get c0))) (ap (fn (x) (g x))))))"
    ));
    assert_eq!(named[2].1, "(-> Unit (! [io st div] Int))");
    assert_eq!(named[3].1, "(-> Unit (! [io st div] Int))");
    // A row fixed in a parameter's own parameter is not on the argument's result spine: no hint.
    let ds = diagnostics(
        "(def h : (-> (-> Int (! [] Int)) Int) (fn (k) (k 1)))\n\
         (def ap2 : (-> (-> (-> Int (! [io] Int)) Int) Int) (fn (q) 0))\n\
         (def u (fn () (ap2 h)))",
    );
    assert_eq!(ds[0].message, "expected effects [io], found []", "{ds:?}");
    assert_eq!(ds[0].hint, None, "{ds:?}");
}

#[test]
fn callbacks_called_with_every_argument_print_flat() {
    assert_eq!(
        types(&format!(
            "{LIST}(def fold (fn (f acc xs) (match xs ((Nil) acc) ((Cons x r) (fold f (f acc x) r)))))\n\
             (def loud (fn (f) (let ((u (println \"x\"))) (f 1 2))))\n\
             (def h : (forall (e) (-> (-> Int Int (! [exn | e] Int)) (! [exn | e] Int))) (fn (f) (f 1 2)))"
        )),
        pairs(&[
            (
                "fold",
                "(forall (a b e) (-> (-> a b (! e a)) a (List b) (! e a)))"
            ),
            (
                "loud",
                "(forall (a e) (-> (-> Int Int (! [io exn | e] a)) (! [io exn | e] a)))"
            ),
            (
                "h",
                "(forall (e) (-> (-> Int Int (! [exn | e] Int)) (! [exn | e] Int)))"
            ),
        ])
    );
}
