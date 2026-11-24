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
