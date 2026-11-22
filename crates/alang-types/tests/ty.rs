use alang_types::*;

#[test]
fn fun_n_is_right_nested() {
    assert_eq!(
        Ty::fun_n(vec![Ty::int(), Ty::bool()], Ty::string()),
        Ty::fun(Ty::int(), Ty::fun(Ty::bool(), Ty::string()))
    );
    assert_eq!(Ty::fun_n(vec![], Ty::int()), Ty::int());
}

#[test]
fn fresh_variables_are_distinct_and_unbound() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let b = tvs.fresh(1);
    assert_ne!(a, b);
    assert_eq!(tvs.resolve(&a), a);
    let Ty::Var(v) = a else {
        panic!("expected a variable")
    };
    assert_eq!(tvs.level(v), 1);
    assert!(!tvs.var_first_order(v));
}

#[test]
fn instantiate_gives_fresh_variables_and_keeps_first_order_flags() {
    let scheme = Scheme {
        vars: vec![
            SchemeVar {
                name: "a".into(),
                first_order: true,
            },
            SchemeVar {
                name: "b".into(),
                first_order: false,
            },
        ],
        ty: Ty::fun(Ty::Gen(0), Ty::Gen(1)),
    };
    let mut tvs = Tvs::new();
    let (t1, inst1) = tvs.instantiate(&scheme, 2);
    let (t2, _) = tvs.instantiate(&scheme, 2);
    assert_ne!(t1, t2);
    assert_eq!(t1, Ty::fun(inst1[0].clone(), inst1[1].clone()));
    let (Ty::Var(a), Ty::Var(b)) = (&inst1[0], &inst1[1]) else {
        panic!("expected variables")
    };
    assert!(tvs.var_first_order(*a));
    assert!(!tvs.var_first_order(*b));
    assert_eq!(tvs.level(*a), 2);
}

#[test]
fn subst_gen_replaces_only_gen() {
    let t = Ty::app("Array", vec![Ty::fun(Ty::Gen(0), Ty::int())]);
    assert_eq!(
        subst_gen(&t, &[Ty::bool()]),
        Ty::app("Array", vec![Ty::fun(Ty::bool(), Ty::int())])
    );
}

#[test]
fn skolems_are_distinct_even_with_the_same_name() {
    let mut tvs = Tvs::new();
    let a1 = tvs.fresh_skolem("a");
    let a2 = tvs.fresh_skolem("a");
    assert_ne!(a1, a2);
}

#[test]
fn letter_names() {
    assert_eq!(letter_name(0), "a");
    assert_eq!(letter_name(25), "z");
    assert_eq!(letter_name(26), "a1");
    assert_eq!(letter_name(53), "b2");
}
