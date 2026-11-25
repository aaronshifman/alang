use alang_types::*;

fn list(t: Ty) -> Ty {
    Ty::app("List", vec![t])
}

fn show(tvs: &Tvs, t: &Ty) -> String {
    type_text(&tvs.to_surface(t, &mut Namer::new()))
}

#[test]
fn flattens_curried_arrows_and_names_variables_in_order() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let b = tvs.fresh(1);
    let t = Ty::fun(a.clone(), Ty::fun(b, list(a)));
    assert_eq!(show(&tvs, &t), "(-> a b (List a))");
}

#[test]
fn function_arguments_stay_parenthesized() {
    let t = Ty::fun(Ty::fun(Ty::int(), Ty::int()), Ty::int());
    assert_eq!(show(&Tvs::new(), &t), "(-> (-> Int Int) Int)");
}

#[test]
fn unit_arguments_are_explicit() {
    assert_eq!(
        show(&Tvs::new(), &Ty::fun(Ty::unit(), Ty::int())),
        "(-> Unit Int)"
    );
}

#[test]
fn generated_names_avoid_skolem_names() {
    let mut tvs = Tvs::new();
    let s = tvs.fresh_skolem("a");
    let v = tvs.fresh(1);
    assert_eq!(show(&tvs, &Ty::fun(v, s)), "(-> b a)");
}

#[test]
fn show_pair_shares_names() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let (x, y) = tvs.show_pair(&list(a.clone()), &Ty::fun(a, Ty::int()));
    assert_eq!(x, "(List a)");
    assert_eq!(y, "(-> a Int)");
}

#[test]
fn prints_bound_variables_through_bindings() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    tvs.unify(&AllFirstOrder, &a, &Ty::bool()).unwrap();
    assert_eq!(show(&tvs, &list(a)), "(List Bool)");
}

struct AllFirstOrder;

impl ConInfo for AllFirstOrder {
    fn con_first_order(&self, _: &str) -> bool {
        true
    }
}

#[test]
fn schemes_print_with_forall() {
    let s = Scheme {
        vars: vec![SchemeVar {
            name: "a".into(),
            first_order: true,
            sendable: false,
        }],
        rows: 0,
        task_rows: vec![],
        ty: Ty::fun(Ty::Gen(0), Ty::fun(Ty::Gen(0), Ty::bool())),
    };
    assert_eq!(type_text(&s.to_surface()), "(forall (a) (-> a a Bool))");
    assert_eq!(type_text(&Scheme::mono(Ty::int()).to_surface()), "Int");
}

#[test]
fn skolem_and_quantified_names_never_collide() {
    let mut tvs = Tvs::new();
    let sk = tvs.fresh_skolem("a");
    let s = Scheme {
        vars: vec![SchemeVar {
            name: "a".into(),
            first_order: false,
            sendable: false,
        }],
        rows: 0,
        task_rows: vec![],
        ty: Ty::fun(Ty::Gen(0), Ty::fun(sk, Ty::int())),
    };
    let t = s.to_surface();
    let text = type_text(&t);
    assert_eq!(text, "(forall (a) (-> a a1 Int))");
    assert_eq!(alang_syntax::parse_type(&text).unwrap(), t);
}

#[test]
fn shared_namer_never_reuses_a_name() {
    let mut tvs = Tvs::new();
    let v = tvs.fresh(1);
    let sk = tvs.fresh_skolem("a");
    let mut namer = Namer::new();
    let first = type_text(&tvs.to_surface(&v, &mut namer));
    let second = type_text(&tvs.to_surface(&sk, &mut namer));
    assert_eq!(first, "a");
    assert_eq!(second, "a1");
}

#[test]
fn distinct_skolems_with_one_name_print_differently() {
    let mut tvs = Tvs::new();
    let s1 = tvs.fresh_skolem("a");
    let s2 = tvs.fresh_skolem("a");
    assert_eq!(
        show(&tvs, &Ty::fun(s1.clone(), Ty::fun(s2, s1))),
        "(-> a a1 a)"
    );
}

#[test]
fn to_surface_with_params_names_gen() {
    let tvs = Tvs::new();
    let field = list(Ty::Gen(0));
    let t = tvs.to_surface_with_params(&field, &["elem".to_string()], &mut Namer::new());
    assert_eq!(type_text(&t), "(List elem)");
}

/// `[labels | e]`.
fn row(labels: Labels, e: &Ty) -> Ty {
    Ty::open_row(labels, e.clone())
}

#[test]
fn effectful_multi_argument_arrows_print_flat() {
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let int = Ty::int;
    let io = Labels::IO;
    let none = Labels::EMPTY;
    // A partial application whose row is the full call's, as calling a callback with every
    // argument infers it. Only the full call's row counts as shown, so `e` occurs once.
    let t = Ty::arrow(int(), row(none, &e), Ty::arrow(int(), row(none, &e), int()));
    assert_eq!(show(&tvs, &t), "(-> Int Int Int)");
    // Three arguments, and labels on the last row.
    let t = Ty::arrow(
        int(),
        row(none, &e),
        Ty::arrow(int(), row(none, &e), Ty::arrow(int(), row(io, &e), int())),
    );
    assert_eq!(show(&tvs, &t), "(-> Int Int Int (! [io] Int))");
    // Labels the full call's row has too.
    let t = Ty::arrow(int(), row(io, &e), Ty::arrow(int(), row(io, &e), int()));
    assert_eq!(show(&tvs, &t), "(-> Int Int (! [io] Int))");
    // As a callback.
    let cb = Ty::arrow(int(), row(none, &e), Ty::arrow(int(), row(none, &e), int()));
    assert_eq!(
        show(&tvs, &Ty::arrow(cb, row(Labels::EXN, &e), int())),
        "(-> (-> Int Int (! e Int)) (! [exn | e] Int))"
    );
}

#[test]
fn arrows_whose_partial_application_does_more_stay_curried() {
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let e2 = tvs.fresh_row(1);
    let int = Ty::int;
    let none = Labels::EMPTY;
    // A label only the partial application has.
    let t = Ty::arrow(
        int(),
        row(Labels::IO, &e),
        Ty::arrow(int(), row(none, &e), int()),
    );
    assert_eq!(show(&tvs, &t), "(-> Int (! [io | e] (-> Int (! e Int))))");
    // A different row variable (shown, as it occurs twice).
    let t = Ty::arrow(
        Ty::arrow(int(), row(none, &e2), int()),
        row(none, &e),
        Ty::arrow(
            int(),
            row(none, &e2),
            Ty::arrow(int(), row(none, &e), int()),
        ),
    );
    assert_eq!(
        show(&tvs, &t),
        "(-> (-> Int (! e Int)) (! e1 (-> Int (! e (-> Int (! e1 Int))))))"
    );
    // A closed row.
    let t = Ty::arrow(
        int(),
        Ty::closed_row(Labels::IO),
        Ty::arrow(int(), Ty::closed_row(Labels::IO), int()),
    );
    assert_eq!(show(&tvs, &t), "(-> Int (! [io] (-> Int (! [io] Int))))");
}

#[test]
fn exact_printing_still_shows_every_row() {
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let t = Ty::arrow(
        Ty::int(),
        row(Labels::EMPTY, &e),
        Ty::arrow(Ty::int(), row(Labels::EMPTY, &e), Ty::int()),
    );
    assert_eq!(
        type_text(&tvs.to_surface_exact(&t, &mut Namer::new())),
        "(-> Int (! e (-> Int (! e Int))))"
    );
}

#[test]
fn a_row_hidden_by_flattening_does_not_count_as_shown() {
    // `e` occurs only in the chain: once shown, so it is elided like any other.
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let t = Ty::arrow(
        Ty::int(),
        row(Labels::EMPTY, &e),
        Ty::arrow(Ty::int(), row(Labels::EMPTY, &e), Ty::int()),
    );
    let t = Ty::fun(t, Ty::int());
    assert_eq!(show(&tvs, &t), "(-> (-> Int Int Int) Int)");
}

#[test]
fn show_pair_prints_curried_what_would_print_alike_flat() {
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let int = Ty::int;
    let tail = Ty::arrow(int(), row(Labels::EMPTY, &e), int());
    let shared = Ty::arrow(int(), row(Labels::EMPTY, &e), tail.clone());
    let pure = Ty::arrow(int(), Ty::pure_row(), tail);
    let (x, y) = tvs.show_pair(&shared, &pure);
    assert_ne!(x, y);
    assert_eq!(
        (x.as_str(), y.as_str()),
        (
            "(-> Int (! e (-> Int (! e Int))))",
            "(-> Int Int (! e Int))"
        )
    );
    // Types that print apart flat stay flat.
    let (x, y) = tvs.show_pair(&shared, &Ty::int());
    assert_eq!((x.as_str(), y.as_str()), ("(-> Int Int Int)", "Int"));
}
