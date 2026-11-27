#![allow(clippy::result_large_err)]

use alang_syntax::{parse_expr, parse_program};
use alang_types::*;

const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))\n";
const ASK: &str = "(effect Ask (ask : (-> Int)))\n";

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
fn operations_are_values_with_their_effect_in_the_row() {
    assert_eq!(
        types(&format!(
            "{STATE}(def g get)\n(def p put)\n(def incr (fn () (put (+ (get) 1))))"
        )),
        pairs(&[
            ("g", "(forall (a) (-> Unit (! [(State a)] a)))"),
            ("p", "(forall (a) (-> a (! [(State a)] Unit)))"),
            ("incr", "(-> Unit (! [(State Int)] Unit))"),
        ])
    );
}

#[test]
fn multi_argument_operations_put_the_label_on_the_innermost_arrow() {
    assert_eq!(
        types("(effect Kv (set : (-> String Int Unit)))\n(def s set)\n(def s1 (fn (k) (set k)))"),
        pairs(&[
            ("s", "(-> String Int (! [Kv] Unit))"),
            ("s1", "(-> String Int (! [Kv] Unit))"),
        ])
    );
}

#[test]
fn rows_in_annotations_name_user_effects() {
    assert_eq!(
        types(&format!(
            "{ASK}(def f : (-> Unit (! [Ask] Int)) (fn () (ask)))"
        )),
        pairs(&[("f", "(-> Unit (! [Ask] Int))")])
    );
    assert_eq!(
        errors(&format!(
            "{ASK}(def f : (-> Unit (! [] Int)) (fn () (ask)))"
        )),
        pairs(&[("type.effect_mismatch", "f/body/fn-body")])
    );
    assert_eq!(
        errors("(def f : (-> Unit (! [Nope] Int)) (fn () 1))"),
        pairs(&[("type.unknown_effect", "f/type/result/row")])
    );
    assert_eq!(
        errors(&format!(
            "{STATE}(def f : (-> Unit (! [State] Int)) (fn () 1))"
        )),
        pairs(&[("type.kind_mismatch", "f/type/result/row")])
    );
}

#[test]
fn malformed_effects_are_refused() {
    assert_eq!(
        errors("(effect Empty)"),
        pairs(&[("type.handler_ops", "Empty")])
    );
    assert_eq!(
        errors("(effect E (op : (-> (-> Int (! [io] Int)) Int)))"),
        pairs(&[("type.misplaced_effect", "E/op[0]/sig/arg[0]/result")])
    );
    assert_eq!(
        errors("(effect E (op : (-> a Int)))"),
        pairs(&[("type.unbound_type_var", "E/op[0]/sig/arg[0]")])
    );
    assert_eq!(
        errors("(effect E (op : (-> Int)) (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_def", "E/op[1]")])
    );
    assert_eq!(
        errors("(effect E (op : (-> Int)))\n(def op 1)"),
        pairs(&[("resolve.duplicate_def", "op")])
    );
    assert_eq!(
        errors("(effect E (op : (-> Int)))\n(data E (MkE))"),
        pairs(&[("resolve.duplicate_type", "E")])
    );
}

#[test]
fn effects_may_not_recur_through_data_or_other_effects() {
    assert_eq!(
        errors("(effect R (op : (-> D Int)))\n(data D (MkD (-> Int (! [R] Int))))"),
        pairs(&[("type.recursive_effect", "R")])
    );
    assert_eq!(
        types("(data Box (MkBox Int))\n(effect R (op : (-> Box Int)))\n(def f op)").len(),
        1
    );
}

#[test]
fn nested_arrows_in_operations_have_every_builtin_effect() {
    assert_eq!(
        types("(effect E (op : (-> (-> Int Int) Int)))\n(def f op)"),
        pairs(&[(
            "f",
            "(-> (-> Int (! [io st exn div async] Int)) (! [E] Int))"
        )])
    );
}

#[test]
fn data_and_effects_are_checked_in_dependency_order_whatever_the_source_order() {
    assert_eq!(
        types(
            "(data H (MkH (-> Int (! [Log] Int))))\n\
             (effect Log (logs : (-> Msg Unit)))\n\
             (data Msg (MkMsg String))\n\
             (def say (fn (s) (logs (MkMsg s))))"
        ),
        pairs(&[("say", "(-> String (! [Log] Unit))")])
    );
}

#[test]
fn an_operation_clashes_with_built_ins_and_other_effects_operations() {
    assert_eq!(
        errors("(effect E (print : (-> Int)))"),
        pairs(&[("resolve.builtin_name", "E/op[0]")])
    );
    assert_eq!(
        errors("(effect E (op : (-> Int)))\n(effect F (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_def", "F/op[0]")])
    );
}

fn diags(src: &str) -> Vec<alang_syntax::Diagnostic> {
    check_program(&Env::new(), &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
}

fn errors_in(env: &Env, src: &str) -> Vec<(String, String)> {
    let mut v: Vec<(String, String)> = check_program(env, &parse_program(src).unwrap())
        .err()
        .unwrap_or_else(|| panic!("{src}: expected errors"))
        .into_iter()
        .map(|d| (d.code, d.path.unwrap_or_default()))
        .collect();
    v.sort();
    v
}

fn stored(src: &str) -> Env {
    run(src).unwrap_or_else(|e| panic!("{src}: {e:?}")).env
}

fn hint_of(src: &str, code: &str) -> String {
    diags(src)
        .into_iter()
        .find(|d| d.code == code)
        .unwrap_or_else(|| panic!("{src}: no {code}"))
        .hint
        .unwrap_or_default()
}

#[test]
fn an_effect_may_not_take_a_known_type_or_effect_name() {
    assert_eq!(
        errors("(effect Int (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_type", "Int")])
    );
    let env = stored("(data Box (MkBox Int))\n(effect Log (logs : (-> String Unit)))");
    assert_eq!(
        errors_in(&env, "(effect Box (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_type", "Box")])
    );
    assert_eq!(
        errors_in(&env, "(effect Log (op : (-> Int)))"),
        pairs(&[("resolve.duplicate_type", "Log")])
    );
    assert_eq!(
        errors_in(&env, "(data Log (MkLog))"),
        pairs(&[("resolve.duplicate_type", "Log")])
    );
}

#[test]
fn an_operation_clashes_with_stored_definitions_and_operations() {
    let env = stored("(effect Log (logs : (-> String Unit)))\n(def taken 1)");
    assert_eq!(
        errors_in(&env, "(effect E (taken : (-> Int)))"),
        pairs(&[("resolve.duplicate_def", "E/op[0]")])
    );
    assert_eq!(
        errors_in(&env, "(effect E (logs : (-> Int)))"),
        pairs(&[("resolve.duplicate_def", "E/op[0]")])
    );
    assert_eq!(
        errors_in(&env, "(def logs 1)"),
        pairs(&[("resolve.duplicate_def", "logs")])
    );
}

#[test]
fn a_recursive_effect_is_the_only_error_it_causes() {
    assert_eq!(
        errors(
            "(effect A (a : (-> B Int)))\n\
             (data B (MkB (-> Int (! [A] Int))))\n\
             (data C (MkC (-> Int (! [A] Int))))\n\
             (def f a)"
        ),
        pairs(&[("type.recursive_effect", "A")])
    );
}

#[test]
fn effects_may_not_recur_through_each_other() {
    assert_eq!(
        errors(
            "(effect A (a : (-> DA Int)))\n\
             (data DA (MkDA (-> Int (! [B] Int))))\n\
             (effect B (b : (-> DB Int)))\n\
             (data DB (MkDB (-> Int (! [A] Int))))"
        ),
        pairs(&[
            ("type.recursive_effect", "A"),
            ("type.recursive_effect", "B")
        ])
    );
}

#[test]
fn effects_may_not_recur_through_a_label_in_a_data_argument() {
    assert_eq!(
        errors(
            "(data (L a) (N) (K a (L a)))\n\
             (effect R (op : (-> D Int)))\n\
             (data D (MkD (L (-> Int (! [R] Int)))))"
        ),
        pairs(&[("type.recursive_effect", "R")])
    );
}

#[test]
fn a_written_row_in_an_operation_is_misplaced_not_recursive() {
    assert_eq!(
        errors("(effect E (op : (-> (-> Int (! [E] Int)) Int)))"),
        pairs(&[("type.misplaced_effect", "E/op[0]/sig/arg[0]/result")])
    );
}

#[test]
fn a_local_shadows_an_operation() {
    assert_eq!(
        types(&format!("{STATE}(def f (fn (get) (+ get 1)))")),
        pairs(&[("f", "(-> Int Int)")])
    );
}

#[test]
fn operation_schemes_quantify_the_effect_parameters() {
    let env = stored("(effect (E a) (op : (-> a Int a)))\n(effect (U a) (u : (-> Int)))");
    let scheme = |n: &str| {
        let (e, i) = env.op(n).unwrap();
        type_text(&e.ops[i].scheme.to_surface())
    };
    assert_eq!(scheme("op"), "(forall (a) (-> a Int (! [(E a)] a)))");
    assert_eq!(scheme("u"), "(forall (a) (-> Unit (! [(U a)] Int)))");
}

#[test]
fn an_operation_reference_is_core_op() {
    let checked = run(&format!("{STATE}(def g get)")).unwrap();
    assert!(
        matches!(
            &checked.defs[0].body,
            Core::Op { effect, index: 0, .. } if effect == "State"
        ),
        "{:?}",
        checked.defs[0].body
    );
}

#[test]
fn hints_for_misused_names_and_rows() {
    assert!(
        hint_of(
            &format!("{STATE}(def f (fn () (gte)))"),
            "resolve.unknown_var"
        )
        .contains("get")
    );
    assert!(
        hint_of(
            &format!("{ASK}(def f : (-> Ask Int) (fn (x) 1))"),
            "resolve.unknown_type"
        )
        .contains("(! [Ask] T)")
    );
    assert!(
        hint_of(
            "(def f : (-> Unit (! [Int] Int)) (fn () 1))",
            "type.unknown_effect"
        )
        .contains("is a type, not an effect")
    );
    assert!(
        hint_of(
            &format!(
                "{ASK}(effect E (op : (-> (-> Int Int) Int)))\n(def f (fn () (op (fn (x) (ask)))))"
            ),
            "type.effect_mismatch"
        )
        .contains("only built-in effects")
    );
}

#[test]
fn type_declaration_errors_follow_source_order() {
    let src = "(effect E (op : (-> D Int)) (op2 : (-> Zz Int)))\n(data D (MkD Qq))";
    let paths: Vec<String> = diags(src)
        .into_iter()
        .map(|d| d.path.unwrap_or_default())
        .collect();
    assert_eq!(paths, vec!["E/op[1]/sig/arg[0]", "D/ctor[0]/field[0]"]);
}

#[test]
fn a_name_of_the_wrong_kind_is_unknown_not_recursive() {
    // `R` in type position is no edge to the effect `R`: the error is the unknown type.
    let ds = diags("(effect R (op : (-> R Int)))");
    let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, vec!["resolve.unknown_type"], "{ds:?}");
    assert!(
        ds[0].hint.as_deref().unwrap_or("").contains("(! [R] T)"),
        "{:?}",
        ds[0]
    );
}

// Task 4: typing `handle`.

#[test]
fn a_handler_removes_its_label() {
    assert_eq!(
        types(&format!(
            "{ASK}(def twice (fn () (+ (ask) (ask))))\n\
                        (def run (fn (n) (handle (twice) (ask (k) (k n)))))"
        )),
        pairs(&[
            ("twice", "(-> Unit (! [Ask] Int))"),
            ("run", "(-> Int Int)")
        ])
    );
}

#[test]
fn other_effects_flow_out_of_the_body() {
    assert_eq!(
        types(&format!(
            "{ASK}(def run (fn (n) (handle (println (show (ask))) (ask (k) (k n)))))"
        )),
        pairs(&[("run", "(-> Int (! [io exn] Unit))")])
    );
}

#[test]
fn resume_returns_the_handler_result_and_return_maps_the_body_result() {
    assert_eq!(
        types(&format!(
            "{STATE}(def run (fn (s0) (handle (let ((x (get))) (put (+ x 1)))\n\
                         (get (k) (fn (s) ((k s) s)))\n\
                         (put (v k) (fn (s) ((k unit) v)))\n\
                         (return (x) (fn (s) s)))))"
        )),
        // `resume` has the handle's row (spec §3.3), and so does the function the clauses return:
        // one row, so display prints the multi-argument form (exactly, `(-> a (! e (-> Int (! e
        // Int))))`).
        pairs(&[("run", "(forall (a) (-> a Int Int))")])
    );
}

#[test]
fn clauses_run_in_the_outer_context() {
    // The clause performs Ask, which an outer handler handles.
    assert_eq!(
        types(&format!(
            "{ASK}{STATE}(def f (fn () (handle (get) (get (k) (k (ask))) (put (v k) (k unit)))))"
        )),
        pairs(&[("f", "(-> Unit (! [Ask] Int))")])
    );
}

#[test]
fn nested_handlers_of_one_effect_need_equal_arguments() {
    assert_eq!(
        types(&format!(
            "{STATE}(def f (fn () (handle (handle (get) (get (k) (k 1)) (put (v k) (k unit)))\n\
                         (get (k) (k 2)) (put (v k) (k unit)))))"
        )),
        pairs(&[("f", "(-> Unit Int)")])
    );
    assert_eq!(
        errors(&format!(
            "{STATE}(def f (fn () (handle (handle (put true) (get (k) (k true)) (put (v k) (k unit)))\n\
                          (get (k) (k (put 1))) (put (v k) (k unit)))))"
        ))[0]
            .0,
        "type.mismatch"
    );
}

#[test]
fn handler_clause_errors_name_the_operation() {
    let e = |body: &str| errors(&format!("{STATE}{ASK}(def f (fn () {body}))"));
    assert_eq!(
        e("(handle 1 (get (k) (k 1)))"),
        pairs(&[("type.handler_ops", "f/body/fn-body")])
    ); // put missing
    assert_eq!(
        e("(handle 1 (get (k) (k 1)) (get (k) (k 1)) (put (v k) (k unit)))"),
        pairs(&[("type.handler_ops", "f/body/fn-body/clause[1]")])
    );
    assert_eq!(
        e("(handle 1 (get (k) (k 1)) (put (v k) (k unit)) (ask (k) (k 1)))"),
        pairs(&[("type.handler_ops", "f/body/fn-body/clause[2]")])
    );
    assert_eq!(
        e("(handle 1 (get (x k) (k 1)) (put (v k) (k unit)))"),
        pairs(&[("type.handler_ops", "f/body/fn-body/clause[0]")])
    );
    assert_eq!(
        e("(handle 1 (return (x) x))"),
        pairs(&[("type.handler_ops", "f/body/fn-body")])
    );
}

#[test]
fn the_missing_operation_is_in_the_hint() {
    let src = format!("{STATE}(def f (fn () (handle 1 (get (k) (k 1)))))");
    let ds = check_program(&Env::new(), &parse_program(&src).unwrap()).unwrap_err();
    assert!(
        ds[0].hint.as_deref().unwrap_or("").contains("put"),
        "{:?}",
        ds[0]
    );
}

#[test]
fn a_recursive_call_in_a_clause_is_not_structural() {
    // Under a clause (a lambda body), a recursive call is a div site (H17).
    assert_eq!(
        types(&format!(
            "{ASK}(data (List a) (Nil) (Cons a (List a)))\n\
                        (def f (fn (xs) (match xs ((Nil) 0) ((Cons y ys) (handle (ask) (ask (k) (k (f ys))))))))"
        )),
        pairs(&[("f", "(forall (a) (-> (List a) (! [div] Int)))")])
    );
}

#[test]
fn handler_clause_binders_and_unknown_operations() {
    let e = |body: &str| errors(&format!("{STATE}(def f (fn () {body}))"));
    assert_eq!(
        e("(handle 1 (get (k) (k 1)) (putt (v k) (k unit)))"),
        pairs(&[("resolve.unknown_var", "f/body/fn-body/clause[1]")])
    );
    // A clause's binders are monomorphic and typed by the operation.
    assert_eq!(
        e("(handle 1 (get (k) (k 1)) (put (v k) (k (+ v true))))"),
        pairs(&[(
            "type.mismatch",
            "f/body/fn-body/clause[1]/clause-body/arg[0]/arg[1]"
        )])
    );
}

#[test]
fn handle_is_core_handle_with_clauses_in_operation_order() {
    let checked = run(&format!(
        "{STATE}(def f (fn () (handle (get) (put (v k) (k unit)) (get (k) (k 1)) (return (x) x))))"
    ))
    .unwrap();
    let Core::Lam { body, .. } = &checked.defs[0].body else {
        panic!("{:?}", checked.defs[0].body)
    };
    let Core::Handle {
        effect,
        inst,
        clauses,
        ret,
        ..
    } = &**body
    else {
        panic!("{body:?}")
    };
    assert_eq!(effect, "State");
    assert_eq!(inst, &vec![Ty::int()]);
    // get: Lam(k) body; put: Lam(v) Lam(k) body.
    assert!(matches!(&clauses[0], Core::Lam { body, .. } if !matches!(**body, Core::Lam { .. })));
    assert!(matches!(&clauses[1], Core::Lam { body, .. } if matches!(**body, Core::Lam { .. })));
    assert!(ret.is_some());
}

#[test]
fn one_label_per_name_holds_in_every_nested_row() {
    // `g`'s row is the handle body's `[(State Bool) | e]`; `put 1` then gives `e` a
    // `(State Int)`. Two State labels with different arguments in one row are refused.
    let src = format!(
        "{STATE}(def f (fn (g) (let ((x (handle (g unit) (get (k) (k true)) (put (v k) (k unit))))) (put 1))))"
    );
    // Reported at the handle whose body row has the two labels.
    assert_eq!(
        errors(&src),
        pairs(&[("type.effect_mismatch", "f/body/fn-body/bind[0]")])
    );
    // The same at a local generalized `let`, and in an evaluated expression.
    let src = format!(
        "{STATE}(def h (fn () (let ((f (fn (g) (let ((x (handle (g unit) (get (k) (k true)) (put (v k) (k unit))))) (put 1))))) 0)))"
    );
    assert_eq!(
        errors(&src),
        pairs(&[(
            "type.effect_mismatch",
            "h/body/fn-body/bind[0]/fn-body/bind[0]"
        )])
    );
    let env = stored(STATE);
    let e = parse_expr(
        "(fn (g) (let ((x (handle (g unit) (get (k) (k true)) (put (v k) (k unit))))) (put 1)))",
    )
    .unwrap();
    assert_eq!(
        check_expr(&env, &e).unwrap_err()[0].code,
        "type.effect_mismatch"
    );
}

#[test]
fn a_caf_may_not_perform() {
    assert_eq!(
        errors(&format!("{ASK}(def x (ask))")),
        pairs(&[("type.unhandled_effect", "x/body")])
    );
}

#[test]
fn an_evaluated_expression_may_not_perform() {
    let env = stored(ASK);
    let d = check_expr(&env, &parse_expr("(ask)").unwrap()).unwrap_err();
    assert_eq!(d[0].code, "type.unhandled_effect");
    assert!(check_expr(&env, &parse_expr("(fn () (ask))").unwrap()).is_ok());
}

#[test]
fn label_arguments_that_differ_are_an_effect_mismatch_not_a_crash() {
    let code = |src: &str| {
        let ds = diags(&format!("{STATE}{src}"));
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert!(
            matches!(
                ds[0].code.as_str(),
                "type.effect_mismatch" | "type.mismatch"
            ),
            "{ds:?}"
        );
        ds[0].clone()
    };
    let d = code("(def f (fn () (let ((y (put 1))) (put true))))");
    assert_eq!(d.code, "type.effect_mismatch", "{d:?}");
    assert!(
        d.message.contains("Int") && d.message.contains("Bool"),
        "{d:?}"
    );
    code("(def f : (-> Unit (! [(State Int)] Unit)) (fn () (put true)))");
    code(
        "(def g : (-> Unit (! [(State Bool)] Unit)) (fn () (put true)))\n\
         (def f : (-> Unit (! [(State Int)] Unit)) (fn () (g)))",
    );
    code(
        "(def f : (forall (e) (-> (-> Unit (! [(State Bool) | e] Unit)) (! [(State Int) | e] Unit)))\n\
         (fn (g) (let ((u (put 1))) (g unit))))",
    );
}

#[test]
fn one_label_per_name_does_not_depend_on_source_order() {
    // An inner State Bool handler, and a State Int around it: before or after the handle.
    let handler = "(handle (get) (get (k) (k true)) (put (v k) (k unit)))";
    let before = diags(&format!(
        "{STATE}(def f (fn () (let ((u (put 7))) {handler})))"
    ));
    let after = diags(&format!(
        "{STATE}(def f (fn () (let ((x {handler})) (put 7))))"
    ));
    // Forwarding from a clause to the outer State Int is refused too (U3).
    let forward = diags(&format!(
        "{STATE}(def f (fn () (handle (get) (get (k) (let ((u (put 7))) (k true))) (put (v k) (k unit)))))"
    ));
    // The same diagnostic, each at its handle.
    let key = |ds: &[alang_syntax::Diagnostic]| {
        ds.iter()
            .map(|d| (d.code.clone(), d.message.clone(), d.hint.clone()))
            .collect::<Vec<_>>()
    };
    assert_eq!(key(&before), key(&after), "{before:?}\n{after:?}");
    assert_eq!(key(&before), key(&forward), "{before:?}\n{forward:?}");
    assert_eq!(before[0].code, "type.effect_mismatch");
    assert_eq!(before[0].path.as_deref(), Some("f/body/fn-body/let-body"));
    assert_eq!(after[0].path.as_deref(), Some("f/body/fn-body/bind[0]"));
    assert_eq!(forward[0].path.as_deref(), Some("f/body/fn-body"));
}

#[test]
fn rows_print_as_rows_in_expected_actual_pairs() {
    // Unify errors can carry rows (label-argument and row mismatches); printing never panics.
    let mut tvs = Tvs::new();
    let tail = tvs.fresh_row(0);
    let row = Ty::open_row_with(
        Labels::IO,
        vec![ULabel {
            name: "State".into(),
            args: vec![Ty::int()],
        }],
        tail,
    );
    let (a, b) = tvs.show_pair(&row, &Ty::closed_row(Labels::EMPTY));
    assert_eq!((a.as_str(), b.as_str()), ("[io (State Int)]", "[]"));
}

/// Every variable a printed scheme quantifies occurs in its type.
fn no_unused_quantifier(scheme: &str) {
    let Some(rest) = scheme.strip_prefix("(forall (") else {
        return;
    };
    let (vars, ty) = rest.split_once(')').unwrap();
    let words: Vec<&str> = ty
        .split(|c: char| !c.is_alphanumeric())
        .filter(|w| !w.is_empty())
        .collect();
    for v in vars.split_whitespace() {
        assert!(words.contains(&v), "`{v}` is unused in {scheme}");
    }
}

#[test]
fn merging_labels_happens_before_quantifying() {
    let hb = "(handle (get) (get (k) (k true)) (put (v k) (k unit)))";
    assert_eq!(
        types(&format!("{STATE}(def f (fn (z) (let ((x {hb})) (put z))))")),
        pairs(&[("f", "(-> Bool (! [(State Bool)] Unit))")])
    );
    assert_eq!(
        types(&format!(
            "{STATE}(def f (fn (z) (let ((x (handle ((fn (w) w) (get)) (get (k) (k z)) (put (v k) (k unit))))) (put true))))"
        )),
        pairs(&[("f", "(-> Bool (! [(State Bool)] Unit))")])
    );
    let ts = types(&format!(
        "{STATE}(def f (fn (g z) (let ((x (handle (g unit) (get (k) (k z)) (put (v k) (k unit))))) (put z))))"
    ));
    no_unused_quantifier(&ts[0].1);
}

#[test]
fn a_caf_with_a_handle_conflict_reports_only_the_conflict() {
    // The clause forwards to an outer State Int, which a CAF cannot have: the conflict explains it.
    let ds = diags(&format!(
        "{STATE}(def x (handle (get) (get (k) (let ((u (put 7))) (k true))) (put (v k) (k unit))))"
    ));
    let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(codes, vec!["type.effect_mismatch"], "{ds:?}");
}

#[test]
fn a_spawned_thunk_may_not_perform_a_user_effect() {
    let e = errors(&format!(
        "{ASK}(def f (fn () (scope (fn (s) (await (spawn s (fn () (ask))))))))"
    ));
    assert_eq!(e[0].0, "type.unhandled_effect");
    // Handling inside the thunk is fine.
    assert_eq!(
        types(&format!(
            "{ASK}(def f (fn () (scope (fn (s) (await (spawn s (fn () (handle (ask) (ask (k) (k 1))))))))))"
        )),
        pairs(&[("f", "(-> Unit (! [exn async] Int))")])
    );
}

#[test]
fn the_task_row_flag_survives_polymorphism() {
    // `go` passes its thunk to spawn; calling it with a performing thunk is refused.
    let e = errors(&format!(
        "{ASK}(def go (fn (s f) (spawn s f)))\n\
                             (def bad (fn () (scope (fn (s) (await (go s (fn () (ask))))))))"
    ));
    assert_eq!(e[0].0, "type.unhandled_effect");
    assert_eq!(
        e[0].1,
        "bad/body/fn-body/arg[0]/fn-body/arg[0]/arg[1]/fn-body"
    );
}

#[test]
fn timeout_and_race_thunks_are_tasks_too() {
    assert_eq!(
        errors(&format!("{ASK}(def f (fn () (timeout 10 (fn () (ask)))))"))[0].0,
        "type.unhandled_effect"
    );
    assert_eq!(
        errors(&format!(
            "{ASK}(def f (fn () (race (fn () (ask)) (fn () 1))))"
        ))[0]
            .0,
        "type.unhandled_effect"
    );
}

#[test]
fn scope_and_with_mutex_run_on_the_current_task() {
    assert_eq!(
        types(&format!("{ASK}(def f (fn () (scope (fn (s) (ask)))))")),
        pairs(&[("f", "(-> Unit (! [exn async Ask] Int))")])
    );
}

#[test]
fn an_annotated_task_row_is_flagged_by_the_body() {
    assert_eq!(
        errors(&format!("{ASK}(def go : (forall (a e) (-> Scope (-> Unit (! e a)) (! [exn async | e] (Task a))))\n\
                           (fn (s f) (spawn s f)))\n\
                         (def bad (fn () (scope (fn (s) (await (go s (fn () (ask))))))))"))[0].0,
        "type.unhandled_effect"
    );
}

#[test]
fn a_pure_thunk_may_start_a_task_under_a_handler() {
    // The thunk's row is linked to the call's, not shared with it (H23).
    for call in [
        "(scope (fn (s) (await (spawn s (fn () 1)))))",
        "(timeout 10 (fn () 1))",
        "(race (fn () 1) (fn () 2))",
    ] {
        types(&format!(
            "{ASK}(def f (fn () (handle (+ (ask) (let ((x {call})) 0)) (ask (k) (k 1)))))"
        ));
    }
}

#[test]
fn a_wrapper_shares_its_thunk_row_with_its_callers() {
    // Links never reach a scheme (H24): a wrapper's thunk row is its call's row, as in V3, so
    // it can't be called where a user effect is in scope, even with a pure thunk.
    let go = "(def go (fn (s f) (spawn s f)))\n";
    assert_eq!(
        types(go),
        pairs(&[(
            "go",
            "(forall (a e) (-> Scope (-> Unit (! e a)) (! [exn async | e] (Task a))))"
        )])
    );
    let src = format!(
        "{ASK}{go}(def ok (fn () (handle (+ (ask) (scope (fn (s) (await (go s (fn () 1)))))) (ask (k) (k 1)))))"
    );
    assert_eq!(errors(&src)[0].0, "type.unhandled_effect");
    assert!(
        hint_of(&src, "type.unhandled_effect").contains("call spawn, timeout or race directly")
    );
    let e = errors(&format!(
        "{ASK}{go}(def bad (fn () (handle (scope (fn (s) (await (go s (fn () (ask)))))) (ask (k) (k 1)))))"
    ));
    assert_eq!(e[0].0, "type.unhandled_effect");
}

#[test]
fn a_thunks_builtin_effects_reach_the_caller() {
    assert_eq!(
        types("(def f (fn () (scope (fn (s) (await (spawn s (fn () (println \"hi\"))))))))"),
        pairs(&[("f", "(-> Unit (! [io exn async] Unit))")])
    );
    assert_eq!(
        errors(
            "(def f : (-> Unit (! [exn async] Unit)) (fn () (scope (fn (s) (await (spawn s (fn () (println \"hi\"))))))))"
        )[0]
        .0,
        "type.effect_mismatch"
    );
}

#[test]
fn an_annotated_wrapper_behaves_as_an_inferred_one() {
    let src = format!(
        "{ASK}(def go : (forall (a e) (-> Scope (-> Unit (! e a)) (! [exn async | e] (Task a))))\n\
           (fn (s f) (spawn s f)))\n\
         (def f (fn () (handle (+ (ask) (scope (fn (s) (await (go s (fn () 1)))))) (ask (k) (k 1)))))"
    );
    let hint = hint_of(&src, "type.unhandled_effect");
    assert!(
        hint.contains("call spawn, timeout or race directly"),
        "{hint}"
    );
    assert!(!hint.contains("annotation"), "{hint}");
}

/// Each of these loses a thunk's io if a link outlives inference (H24, Task 6 review).
#[test]
fn a_link_never_loses_a_thunks_effects() {
    let cases = [
        // The link's call row is generalized (a local wrapper) while the thunk row is outer.
        "(def outer (fn (s t) (let ((go (fn (u) (spawn s t)))) (go unit))))\n\
         (def use : (-> Scope (! [exn async] (Task Unit))) (fn (s) (outer s (fn () (println \"x\")))))",
        // The call row is closed by an annotation while the thunk row is quantified.
        "(def run-pure : (forall (y) (-> (-> Int (! [exn async] y)) (! [exn async] y))) (fn (g) (g 0)))\n\
         (def go (fn (s f) (run-pure (fn (u) (spawn s f)))))\n\
         (def leak (fn () (scope (fn (s) (await (go s (fn () (println \"hi\"))))))))",
        // A local wrapper generalizes the call row and the thunk row together.
        "(def f (fn (s h) (let ((go (fn (t) (let ((u (h))) (spawn s t))))) (go (fn () (println \"x\"))))))\n\
         (def g : (-> Scope (! [exn async] (Task Unit))) (fn (s) (f s (fn () unit))))",
        // Two links from one thunk row.
        "(def go (fn (s f) (let ((x (spawn s f))) (fn () (spawn s f)))))\n\
         (def use : (-> Scope (! [io exn async] (-> Unit (! [exn async] (Task Unit))))) (fn (s) (go s (fn () (println \"x\")))))",
        // A recursive group.
        "(def go (fn (s f n) (if (eq n 0) (spawn s f) (let ((z (user s f))) (spawn s f)))))\n\
         (def user (fn (s t) (the (-> Unit (! [exn async div] (Task Int))) (fn () (go s t 0)))))\n\
         (def bad : (-> Scope (! [exn async div] (Task Int))) (fn (s) (go s (fn () (let ((u (println \"x\"))) 1)) 0)))",
    ];
    for src in cases {
        let e = errors(src);
        assert!(
            e.iter()
                .any(|(c, _)| c == "type.effect_mismatch" || c == "type.unhandled_effect"),
            "{src}: {e:?}"
        );
    }
}

#[test]
fn a_task_row_found_late_reaches_uses_in_the_same_group() {
    // `bad` is checked before `go`'s body flags `e`: the group's fixpoint catches it.
    let e = errors(&format!(
        "{ASK}(def go : (forall (a e) (-> Scope (-> Unit (! e a)) (! [exn async div | e] (Task a))))\n\
           (fn (s f) (let ((u bad)) (spawn s f))))\n\
         (def bad (fn () (scope (fn (s) (await (go s (fn () (ask))))))))"
    ));
    assert_eq!(e[0].0, "type.unhandled_effect");
    // A local wrapper flags its quantified row when generalized.
    assert_eq!(
        errors(&format!(
            "{ASK}(def f (fn () (scope (fn (s) (let ((go (fn (t) (spawn s t)))) (await (go (fn () (ask)))))))))"
        ))[0]
        .0,
        "type.unhandled_effect"
    );
}

#[test]
fn property_effects_and_mains_name_user_labels() {
    let env = stored(ASK);
    let law = check_expr(&env, &parse_expr("(fn (n) (eq (ask) n))").unwrap()).unwrap();
    let (labels, user) = property_effects(&env, &law.scheme, law.effects, None);
    assert!(labels.is_empty());
    assert_eq!(
        user.iter().map(|u| u.name.as_str()).collect::<Vec<_>>(),
        ["Ask"]
    );
    assert_eq!(user_spine_labels(&law.scheme), ["Ask"]);
    let handled = check_expr(
        &env,
        &parse_expr("(fn (n) (eq (handle (ask) (ask (k) (k n))) n))").unwrap(),
    )
    .unwrap();
    assert!(
        property_effects(&env, &handled.scheme, handled.effects, None)
            .1
            .is_empty()
    );
}

#[test]
fn a_wrappers_callers_are_not_task_rows() {
    // Sharing makes `go`'s thunk row `use`'s latent row, but it occurs in no argument of
    // `use`, so the flag stops there (H24) and doesn't reach every transitive caller.
    let src = format!(
        "{ASK}(def go (fn (s f) (spawn s f)))\n\
         (def use (fn (s) (go s (fn () 1))))\n\
         (def use2 (fn (s) (use s)))\n\
         (def ok (fn () (handle (+ (ask) (scope (fn (s) (let ((t (use2 s))) 0)))) (ask (k) (k 1)))))"
    );
    let checked = run(&src).unwrap_or_else(|e| panic!("{e:?}"));
    let task_rows = |n: &str| {
        checked
            .defs
            .iter()
            .find(|d| d.name == n)
            .unwrap()
            .scheme
            .task_rows
            .clone()
    };
    assert_eq!(task_rows("go").len(), 1);
    assert!(task_rows("use").is_empty());
    assert!(task_rows("use2").is_empty());
    // A local wrapper inside a function called under a handle.
    types(&format!(
        "{ASK}(def f (fn (s) (let ((go (fn (t) (spawn s t)))) (go (fn () 1)))))\n\
         (def ok (fn () (handle (+ (ask) (scope (fn (s) (let ((t (f s))) 0)))) (ask (k) (k 1)))))"
    ));
}

#[test]
fn a_task_row_inside_a_data_argument_keeps_its_flag() {
    let e = errors(&format!(
        "{ASK}(data (Sink e) (Sink (-> (-> Unit (! e Int)) (! [exn async | e] (Task Int)))))\n\
         (def mk (fn (s) (Sink (fn (t) (spawn s t)))))\n\
         (def bad (fn (s) (handle (match (mk s) ((Sink g) (let ((t (g (fn () (ask))))) 0))) (ask (k) (k 1)))))"
    ));
    assert!(e.iter().any(|(c, _)| c == "type.unhandled_effect"), "{e:?}");
}

const Y: &str = "(effect (Yield a) (emit : (-> a Unit)))\n";

#[test]
fn a_recursive_definition_keeps_its_label_arguments_polymorphic() {
    // The operation before the reference, after it, and a bare reference.
    assert_eq!(
        types(&format!(
            "{Y}(def e5 (fn (x n) (if (<= n 0) unit (let ((u (emit x))) (e5 x (- n 1))))))\n\
             (def e11 (fn (x n) (if (<= n 0) unit (let ((u (e11 x (- n 1)))) (emit x)))))\n\
             (def e9 (fn (x n) (if (<= n 0) (emit x) (let ((g e9)) unit))))"
        )),
        pairs(&[
            ("e5", "(forall (a) (-> a Int (! [div (Yield a)] Unit)))"),
            ("e11", "(forall (a) (-> a Int (! [div (Yield a)] Unit)))"),
            ("e9", "(forall (a) (-> a Int (! [div (Yield a)] Unit)))"),
        ])
    );
}

#[test]
fn walks_and_mutual_recursion_keep_label_arguments_polymorphic() {
    assert_eq!(
        types(&format!(
            "(data (Tree a) (Leaf) (Node (Tree a) a (Tree a)))\n{Y}\
             (def walk (fn (t) (match t ((Leaf) unit) ((Node l x r) (let ((u (walk l)) (v (emit x))) (walk r))))))"
        )),
        pairs(&[("walk", "(forall (a) (-> (Tree a) (! [(Yield a)] Unit)))")])
    );
    let ts = types(&format!(
        "{Y}(def ev (fn (x n) (if (<= n 0) (emit x) (od x (- n 1)))))\n\
         (def od (fn (x n) (if (<= n 0) unit (let ((u (ev x (- n 1)))) (emit x)))))"
    ));
    assert_eq!(
        ts,
        pairs(&[
            ("ev", "(forall (a) (-> a Int (! [div (Yield a)] Unit)))"),
            ("od", "(forall (a) (-> a Int (! [div (Yield a)] Unit)))"),
        ])
    );
}

#[test]
fn closed_and_annotated_contexts_are_unchanged() {
    // A closed context row: no false effect_mismatch.
    assert_eq!(
        types("(def c : (-> Int (! [div] Int)) (fn (n) (if (<= n 0) 0 (c (- n 1)))))"),
        pairs(&[("c", "(-> Int (! [div] Int))")])
    );
    // An annotated row with a user label.
    assert_eq!(
        types(&format!(
            "{Y}(def e8 : (forall (a) (-> a Int (! [div (Yield a)] Unit))) \
             (fn (x n) (if (<= n 0) (emit x) (e8 x (- n 1)))))"
        )),
        pairs(&[("e8", "(forall (a) (-> a Int (! [div (Yield a)] Unit)))")])
    );
    // A closed annotation that leaves the label out is still refused, at the same code.
    assert_eq!(
        errors(&format!(
            "{Y}(def e7 : (-> Int Int (! [div] Unit)) (fn (x n) (if (<= n 0) (emit x) (e7 x (- n 1)))))"
        ))[0]
            .0,
        "type.effect_mismatch"
    );
}

#[test]
fn a_generator_over_a_list_checks_unannotated() {
    assert_eq!(
        types(&format!(
            "(data (List a) (Nil) (Cons a (List a)))\n{Y}\
             (def each (fn (xs) (match xs ((Nil) unit) ((Cons x r) (let ((u (emit x))) (each r))))))"
        ))
        .into_iter()
        .find(|(n, _)| n == "each")
        .unwrap()
        .1,
        "(forall (a) (-> (List a) (! [(Yield a)] Unit)))"
    );
}

#[test]
fn a_recursive_generator_is_used_at_two_types() {
    let ts = types(&format!(
        "{Y}(def e5 (fn (x n) (if (<= n 0) unit (let ((u (emit x))) (e5 x (- n 1))))))\n\
         (def i (fn () (handle (e5 1 3) (emit (v k) (k unit)))))\n\
         (def b (fn () (handle (e5 true 3) (emit (v k) (k unit)))))"
    ));
    assert_eq!(
        ts[1],
        ("i".to_string(), "(-> Unit (! [div] Unit))".to_string())
    );
    assert_eq!(
        ts[2],
        ("b".to_string(), "(-> Unit (! [div] Unit))".to_string())
    );
    // Inside the group the definition is monomorphic, as any recursive one is.
    assert_eq!(
        types(&format!(
            "{Y}(def f (fn (x n) (if (<= n 0) (emit x) (f true (- n 1)))))"
        )),
        pairs(&[("f", "(-> Bool Int (! [div (Yield Bool)] Unit))")])
    );
}

const SHOWABLE: &str =
    "(data Showable (MkShowable : (forall (a) (-> a (-> a String) Showable))))\n";

#[test]
fn a_pinned_row_left_by_a_let_is_at_the_lets_level() {
    // `g`'s row is pinned (it refers to `f`) and stays free in `g`'s scheme. An existential
    // reaching it from inside a match arm escapes the arm, as when the row was level 0.
    assert_eq!(
        errors(&format!(
            "{Y}{SHOWABLE}(def f (fn (s n)\n\
               (let ((g (fn (u) (let ((z f)) (u unit)))))\n\
                 (match s ((MkShowable x sh) (let ((d (fn (q) (g (fn (w) (emit x)))))) 0))))))"
        ))[0]
            .0,
        "type.skolem_escape"
    );
    assert_eq!(
        errors(&format!(
            "{Y}{SHOWABLE}(data (P a b) (MkP a b))\n\
             (def f (fn (s n) (let ((g (fn (u) (let ((z f)) (u unit)))))\n\
               (MkP (match s ((MkShowable x sh) (let ((d (fn (q) (g (fn (w) (emit x)))))) 0)))\n\
                    (let ((h (fn (q) (g (fn (w) unit))))) 0)))))"
        ))[0]
            .0,
        "type.skolem_escape"
    );
    // A label argument that reached `g`'s pinned row is free in the environment, so `h`
    // can't generalize it.
    assert_eq!(
        errors(&format!(
            "{Y}(def f (fn (x n)\n\
               (let ((g (fn (u) (let ((z f)) (u unit)))))\n\
                 (let ((h (fn (y) (g (fn (w) (emit y))))))\n\
                   (let ((a (handle (h 1) (emit (v k) (k unit))))\n\
                         (b (handle (h true) (emit (v k) (k unit))))) g)))))"
        ))[0]
            .0,
        "type.mismatch"
    );
}

#[test]
fn a_sub_component_uses_a_generator_of_its_group_at_two_types() {
    // Deliberate (H37): `a` is generalized before the annotated `m` closes the group, so `b`
    // may use it at Int and at Bool. The level-0 row of the old fix refused this.
    assert_eq!(
        types(&format!(
            "{Y}(def a (fn (x n) (if (<= n 0) (emit x) (let ((u (m n))) unit))))\n\
             (def b (fn (n) (let ((u (handle (a 1 n) (emit (v k) (k unit)))))\n\
               (handle (a true n) (emit (v k) (k unit))))))\n\
             (def m : (-> Int (! [div] Unit)) (fn (n) (b n)))"
        )),
        pairs(&[
            ("a", "(forall (a) (-> a Int (! [div (Yield a)] Unit)))"),
            ("b", "(-> Int (! [div] Unit))"),
            ("m", "(-> Int (! [div] Unit))"),
        ])
    );
}

const FAIL: &str = "(effect Fail (fail : (-> Unit)))\n";

#[test]
fn a_handle_around_a_recursive_call_removes_its_label() {
    // nest4: `walk` handles `Fail` around its own recursive call, so it doesn't perform it.
    assert_eq!(
        types(&format!(
            "{FAIL}(def walk (fn (n) (if (<= n 0) 0 (match (handle (Some (walk (- n 1))) (fail (k) (None))) ((None) 0) ((Some x) (+ x 1))))))\n\
             (def main (fn () (println (show (walk 200000)))))"
        )),
        pairs(&[
            ("walk", "(-> Int (! [div] Int))"),
            ("main", "(-> Unit (! [io exn div] Unit))"),
        ])
    );
}

#[test]
fn a_handle_around_a_mutually_recursive_call_removes_its_label() {
    // `ev` handles `Fail` around its call to `od`; `od` fails and calls `ev` unhandled.
    assert_eq!(
        types(&format!(
            "{FAIL}(def ev (fn (n) (if (<= n 0) 0 (handle (od (- n 1)) (fail (k) 0)))))\n\
             (def od (fn (n) (if (<= n 0) (let ((u (fail))) 0) (ev (- n 1)))))"
        )),
        pairs(&[
            ("ev", "(-> Int (! [div] Int))"),
            ("od", "(-> Int (! [div Fail] Int))"),
        ])
    );
}

#[test]
fn a_recursive_definition_that_also_fails_outside_the_handle_keeps_its_label() {
    // Inside the handle the call is covered; the `fail` outside it is not.
    assert_eq!(
        types(&format!(
            "{FAIL}(def walk (fn (n) (if (<= n 0) (let ((u (fail))) 0) \
             (match (handle (Some (walk (- n 1))) (fail (k) (None))) ((None) 0) ((Some x) (+ x 1))))))"
        )),
        pairs(&[("walk", "(-> Int (! [div Fail] Int))")])
    );
    // So is a recursive call outside the handle, through a let-bound alias.
    assert_eq!(
        types(&format!(
            "{FAIL}(def f (fn (n) (if (<= n 0) (let ((u (fail))) 0) (let ((g f)) (g (- n 1))))))\n\
             (def h (fn () (f 3)))"
        )),
        pairs(&[
            ("f", "(-> Int (! [div Fail] Int))"),
            ("h", "(-> Unit (! [div Fail] Int))"),
        ])
    );
}

#[test]
fn a_handle_of_a_parameterised_effect_around_a_recursive_call_removes_its_label() {
    // `(Yield a)` handled around the recursive call: `each` emits nothing to its caller.
    assert_eq!(
        types(&format!(
            "(data (List a) (Nil) (Cons a (List a)))\n{Y}\
             (def each (fn (xs) (match xs ((Nil) 0) \
              ((Cons x r) (handle (let ((u (emit x))) (each r)) (emit (y k) (+ 1 (k unit))))))))"
        ))
        .into_iter()
        .find(|(n, _)| n == "each")
        .unwrap()
        .1,
        "(forall (a) (-> (List a) Int))"
    );
    // Emitting outside the handle keeps the label, with its argument polymorphic.
    assert_eq!(
        types(&format!(
            "(data (List a) (Nil) (Cons a (List a)))\n{Y}\
             (def each (fn (xs) (match xs ((Nil) 0) \
              ((Cons x r) (let ((v (emit x))) (handle (each r) (emit (y k) (k unit))))))))"
        ))
        .into_iter()
        .find(|(n, _)| n == "each")
        .unwrap()
        .1,
        "(forall (a) (-> (List a) (! [(Yield a)] Int)))"
    );
}

#[test]
fn a_recursive_reference_in_an_uncalled_effectful_lambda_keeps_its_v3_scheme() {
    // No user label in the context: the member's row is shared with it, as before H39, so `f`
    // keeps the lambda's `io exn` (the strings are 246c45d's).
    assert_eq!(
        types("(def f (fn (n) (let ((g (fn () (let ((u (println \"x\"))) (f n))))) 0)))"),
        pairs(&[("f", "(forall (a) (-> a (! [io exn div] Int)))")])
    );
    assert_eq!(
        types(
            "(def f (fn (n) (if (<= n 0) 0 (let ((g (fn () (let ((u (println \"x\"))) (f (- n 1)))))) 1))))\n\
             (def h (fn () (f 2)))"
        ),
        pairs(&[
            ("f", "(-> Int (! [io exn div] Int))"),
            ("h", "(-> Unit (! [io exn div] Int))"),
        ])
    );
}

#[test]
fn under_a_handle_a_recursive_reference_still_shares_builtins() {
    // The reference is in a lambda that fails and prints, never called: its context holds
    // `Fail`, so the use includes `walk`'s row. `Fail` stays out of `walk`'s row, but the
    // lambda's `io exn` are shared with it, as a builtin always was.
    assert_eq!(
        types(&format!(
            "{FAIL}(def walk (fn (n) (if (<= n 0) 0 (handle (let ((g (fn () (let ((u (fail)) (v (println \"x\"))) (walk (- n 1)))))) 0) (fail (k) 0)))))"
        )),
        pairs(&[("walk", "(-> Int (! [io exn div] Int))")])
    );
}

/// Display printing flattens an effectful multi-argument arrow across a partial application
/// whose row is part of the full call's, user labels included (compared by name and
/// arguments), and the printed form reads back as the same type: the same text again, and the
/// same exact form but for the holes flattening leaves.
#[test]
fn effectful_multi_argument_arrows_with_user_labels_print_flat() {
    let src = format!(
        "{STATE}(def twice (fn (f) (let ((u (put 1))) (f 1 2))))\n\
         (def h : (forall (e) (-> (-> Int Int (! [(State Int) | e] Int)) (! [(State Int) | e] Int))) (fn (f) (f 1 2)))\n\
         (def apart : (forall (e) (-> (-> Int (! [(State Int) | e] (-> Int (! e Int)))) (! [(State Int) | e] (-> Int (! e Int))))) (fn (f) (f 1)))\n\
         (def other : (forall (e) (-> (-> Int (! [(State Bool) | e] (-> Int (! [(State Int) | e] Int)))) (! [(State Int) | e] Int))) (fn (f) (let ((u (put 1))) 1)))"
    );
    let checked = run(&src).unwrap();
    let cases = [
        (
            "twice",
            "(forall (a e) (-> (-> Int Int (! [(State Int) | e] a)) (! [(State Int) | e] a)))",
            "(forall (a e e1) (-> (-> Int (! e (-> Int (! [(State Int) | e1] a)))) (! [(State Int) | e1] a)))",
        ),
        (
            "h",
            "(forall (e) (-> (-> Int Int (! [(State Int) | e] Int)) (! [(State Int) | e] Int)))",
            "(forall (e e1) (-> (-> Int (! e (-> Int (! [(State Int) | e1] Int)))) (! [(State Int) | e1] Int)))",
        ),
        // The partial application has a user label the full call lacks.
        (
            "apart",
            "(forall (e) (-> (-> Int (! [(State Int) | e] (-> Int (! e Int)))) (! [(State Int) | e] (-> Int (! e Int)))))",
            "(forall (e) (-> (-> Int (! [(State Int) | e] (-> Int (! e Int)))) (! [(State Int) | e] (-> Int (! e Int)))))",
        ),
        // The same label name with different arguments.
        (
            "other",
            "(forall (e) (-> (-> Int (! [(State Bool) | e] (-> Int (! [(State Int) | e] Int)))) (! [(State Int) | e] Int)))",
            "(forall (e) (-> (-> Int (! [(State Bool) | e] (-> Int (! [(State Int) | e] Int)))) (! [(State Int) | e] Int)))",
        ),
    ];
    for (name, shown, exact_back) in cases {
        let d = checked.defs.iter().find(|d| d.name == name).unwrap();
        let text = type_text(&d.scheme.to_surface());
        assert_eq!(text, shown, "{name}");
        let back = annotation_scheme(
            &checked.env,
            &alang_syntax::parse_type(&text).unwrap(),
            &alang_syntax::AstPath::root("t"),
        )
        .unwrap_or_else(|e| panic!("{name}: {text}: {e:?}"));
        assert_eq!(type_text(&back.to_surface()), text, "{name}");
        assert_eq!(type_text(&back.to_surface_exact()), exact_back, "{name}");
        if shown == exact_back {
            // Nothing flattened, so nothing became a hole.
            assert_eq!(back.ty, d.scheme.ty, "{name}");
        }
    }
}

/// The type of `name` in `src`, which must check.
fn type_of(src: &str, name: &str) -> String {
    types(src)
        .into_iter()
        .find(|(n, _)| n == name)
        .unwrap_or_else(|| panic!("{src}: no {name}"))
        .1
}

const LOG: &str = "(effect Log (logs : (-> Int)))\n";

#[test]
fn a_copied_latent_row_keeps_its_tail_variable() {
    // H39 review, hole8: `a` calls its argument `f`, so `a`'s row ends in `f`'s row variable.
    // A use of `a` under a handle must include that variable, not only `a`'s labels, or `b`
    // drops `f`'s effects and `main` runs `logs` unhandled.
    let src = format!(
        "{FAIL}{LOG}(def a (fn (f n) (if (<= n 0) (f unit) (handle (b f (- n 1)) (fail (k) 0)))))\n\
         (def b (fn (f n) (handle (a f n) (fail (k) 0))))\n\
         (def main (fn () (b (fn (u) (logs)) 2)))"
    );
    assert_eq!(
        type_of(&src, "b"),
        "(forall (e) (-> (-> Unit (! [div | e] Int)) Int (! [div | e] Int)))"
    );
    assert_eq!(type_of(&src, "main"), "(-> Unit (! [div Log] Int))");
    // hole5: the same through a member that also asks, handled by `main`.
    let src = format!(
        "{FAIL}{ASK}{LOG}(def a (fn (f n) (let ((z (ask))) (if (<= n 0) (f unit) (b f (- n 1))))))\n\
         (def b (fn (f n) (handle (a f n) (fail (k) 0))))\n\
         (def main (fn () (handle (b (fn (u) (logs)) 2) (ask (k) (k 1)))))"
    );
    assert_eq!(type_of(&src, "main"), "(-> Unit (! [div Log] Int))");
    // hole3: a builtin leaks the same way.
    let src = format!(
        "{FAIL}{ASK}(def a (fn (f n) (let ((z (ask))) (if (<= n 0) (f unit) (b f (- n 1))))))\n\
         (def b (fn (f n) (handle (a f n) (fail (k) 0))))\n\
         (def main (fn () (handle (b (fn (u) (let ((p (println \"hi\"))) 1)) 2) (ask (k) (k 1)))))"
    );
    assert_eq!(type_of(&src, "main"), "(-> Unit (! [io exn div] Int))");
}

#[test]
fn a_copied_latent_row_of_an_annotated_member_keeps_its_tail_variable() {
    // hole1 and hole2: `m`'s annotated row is `[div | e]`; `w` uses it under a handle. `m`
    // calls `w` with its own rigid `e`, which reaches `w`'s monomorphic type and is closed, so
    // `w` takes only a pure `f`: an effectful argument is refused, never dropped.
    let m = "(def m : (forall (e) (-> (-> Unit (! e Int)) Int (! [div | e] Int))) \
             (fn (f n) (if (<= n 0) (f unit) (w f n))))\n\
             (def w (fn (f n) (match (handle (Some (m f (- n 1))) (fail (k) (None))) ((None) 0) ((Some x) (+ x 1)))))\n";
    assert_eq!(
        type_of(&format!("{FAIL}{m}"), "w"),
        "(-> (-> Unit Int) Int (! [div] Int))"
    );
    assert_eq!(
        errors(&format!(
            "{FAIL}{ASK}{m}(def main (fn () (w (fn (u) (ask)) 3)))"
        )),
        pairs(&[("type.effect_mismatch", "main/body/fn-body/arg[0]/fn-body")])
    );
    assert_eq!(
        errors(&format!(
            "{FAIL}{m}(def main (fn () (w (fn (u) (let ((p (println \"hi\"))) 1)) 3)))"
        )),
        pairs(&[(
            "type.effect_mismatch",
            "main/body/fn-body/arg[0]/fn-body/bind[0]"
        )])
    );
}
