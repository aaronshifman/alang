use alang_types::*;

/// Every constructor is first-order except `Box`.
struct Info;

impl ConInfo for Info {
    fn con_first_order(&self, name: &str) -> bool {
        name != "Box"
    }
}

fn list(t: Ty) -> Ty {
    Ty::app("List", vec![t])
}

fn var_id(t: &Ty) -> TvId {
    match t {
        Ty::Var(v) => *v,
        _ => panic!("expected a variable"),
    }
}

#[test]
fn binds_variables() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let b = tvs.fresh(1);
    tvs.unify(
        &Info,
        &Ty::fun(a.clone(), Ty::bool()),
        &Ty::fun(Ty::int(), b.clone()),
    )
    .unwrap();
    assert_eq!(tvs.zonk(&a), Ty::int());
    assert_eq!(tvs.zonk(&b), Ty::bool());
}

#[test]
fn variable_chains_zonk_fully() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let b = tvs.fresh(1);
    tvs.unify(&Info, &a, &b).unwrap();
    tvs.unify(&Info, &b, &list(Ty::int())).unwrap();
    assert_eq!(tvs.zonk(&a), list(Ty::int()));
}

#[test]
fn reports_the_innermost_mismatch() {
    let mut tvs = Tvs::new();
    assert_eq!(
        tvs.unify(&Info, &list(Ty::int()), &list(Ty::bool())),
        Err(UnifyError::Mismatch(Ty::int(), Ty::bool()))
    );
    assert_eq!(
        tvs.unify(&Info, &Ty::int(), &Ty::fun(Ty::int(), Ty::int())),
        Err(UnifyError::Mismatch(
            Ty::int(),
            Ty::fun(Ty::int(), Ty::int())
        ))
    );
    assert!(matches!(
        tvs.unify(
            &Info,
            &Ty::app("Pair", vec![Ty::int()]),
            &Ty::app("Pair", vec![])
        ),
        Err(UnifyError::Mismatch(..))
    ));
}

#[test]
fn occurs_check() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    assert!(matches!(
        tvs.unify(&Info, &a, &list(a.clone())),
        Err(UnifyError::Occurs(..))
    ));
    // Unifying a variable with itself is fine.
    tvs.unify(&Info, &a, &a).unwrap();
}

#[test]
fn skolems_only_equal_themselves() {
    let mut tvs = Tvs::new();
    let s = tvs.fresh_skolem("a");
    let t = tvs.fresh_skolem("a");
    tvs.unify(&Info, &s, &s).unwrap();
    assert!(matches!(
        tvs.unify(&Info, &s, &Ty::int()),
        Err(UnifyError::Mismatch(..))
    ));
    assert!(matches!(
        tvs.unify(&Info, &s, &t),
        Err(UnifyError::Mismatch(..))
    ));
    // But a variable can be bound to a skolem.
    let v = tvs.fresh(1);
    tvs.unify(&Info, &v, &s).unwrap();
    assert_eq!(tvs.zonk(&v), s);
}

#[test]
fn first_order_variables_reject_functions() {
    let mut tvs = Tvs::new();
    let x = tvs.fresh_with(1, true);
    let f = Ty::fun(Ty::int(), Ty::int());
    assert_eq!(tvs.unify(&Info, &x, &f), Err(UnifyError::NotFirstOrder(f)));
}

#[test]
fn first_order_propagates_into_arguments_and_variables() {
    let mut tvs = Tvs::new();
    let x = tvs.fresh_with(1, true);
    let y = tvs.fresh(1);
    tvs.unify(&Info, &x, &list(y.clone())).unwrap();
    assert!(tvs.var_first_order(var_id(&y)));
    assert!(matches!(
        tvs.unify(&Info, &y, &Ty::fun(Ty::int(), Ty::int())),
        Err(UnifyError::NotFirstOrder(..))
    ));
}

#[test]
fn first_order_rejects_non_first_order_constructors() {
    let mut tvs = Tvs::new();
    let x = tvs.fresh_with(1, true);
    assert!(matches!(
        tvs.unify(&Info, &x, &Ty::con("Box")),
        Err(UnifyError::NotFirstOrder(..))
    ));
}

#[test]
fn first_order_marks_skolems() {
    let mut tvs = Tvs::new();
    let s = tvs.fresh_skolem("a");
    let x = tvs.fresh_with(1, true);
    tvs.unify(&Info, &x, &s).unwrap();
    let Ty::Skolem(id, _) = s else { unreachable!() };
    assert!(tvs.skolem_first_order(id));
}

#[test]
fn binding_lowers_levels() {
    let mut tvs = Tvs::new();
    let outer = tvs.fresh(1);
    let inner = tvs.fresh(3);
    tvs.unify(&Info, &outer, &list(inner.clone())).unwrap();
    assert_eq!(tvs.level(var_id(&inner)), 1);
}

#[test]
fn generalize_quantifies_only_deeper_variables() {
    let mut tvs = Tvs::new();
    let outer = tvs.fresh(1);
    let inner = tvs.fresh_with(2, true);
    let t = Ty::fun(inner.clone(), Ty::fun(outer.clone(), inner.clone()));
    let s = tvs.generalize(&t, 1);
    assert_eq!(
        s.vars,
        vec![SchemeVar {
            name: "a".into(),
            first_order: true,
            sendable: false,
        }]
    );
    assert_eq!(s.ty, Ty::fun(Ty::Gen(0), Ty::fun(outer, Ty::Gen(0))));
}

#[test]
fn generalize_sees_through_bindings() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(2);
    let b = tvs.fresh(2);
    tvs.unify(&Info, &a, &list(b.clone())).unwrap();
    let s = tvs.generalize(&Ty::fun(a, b), 1);
    assert_eq!(s.ty, Ty::fun(list(Ty::Gen(0)), Ty::Gen(0)));
}

#[test]
#[should_panic(expected = "Gen reached unification")]
fn gen_never_reaches_unification() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let _ = tvs.unify(&Info, &a, &Ty::Gen(0));
}

#[test]
fn failed_first_order_bind_mutates_nothing() {
    let mut tvs = Tvs::new();
    let x = tvs.fresh_with(1, true);
    let y = tvs.fresh(3);
    let f = Ty::fun(Ty::int(), Ty::int());
    let r = tvs.unify(&Info, &x, &Ty::app("Pair", vec![y.clone(), f.clone()]));
    assert_eq!(r, Err(UnifyError::NotFirstOrder(f)));
    assert!(!tvs.var_first_order(var_id(&y)));
    assert_eq!(tvs.level(var_id(&y)), 3);
    assert_eq!(tvs.zonk(&x), x);
}

#[test]
fn nested_violation_reports_the_function_subterm() {
    let mut tvs = Tvs::new();
    let x = tvs.fresh_with(1, true);
    let f = Ty::fun(Ty::int(), Ty::bool());
    let t = list(list(f.clone()));
    assert_eq!(tvs.unify(&Info, &x, &t), Err(UnifyError::NotFirstOrder(f)));
}

#[test]
fn var_var_first_order_propagates_in_both_orientations() {
    let mut tvs = Tvs::new();
    let x = tvs.fresh_with(1, true);
    let y = tvs.fresh(1);
    tvs.unify(&Info, &x, &y).unwrap();
    assert!(tvs.var_first_order(var_id(&y)));

    let x = tvs.fresh_with(1, true);
    let y = tvs.fresh(1);
    tvs.unify(&Info, &y, &x).unwrap();
    // `y` is now an alias; whatever it resolves to is first-order.
    assert!(tvs.var_first_order(var_id(&tvs.resolve(&y))));
    assert!(matches!(
        tvs.unify(&Info, &y, &Ty::fun(Ty::int(), Ty::int())),
        Err(UnifyError::NotFirstOrder(..))
    ));
}

#[test]
fn var_var_levels_lower_in_both_orientations() {
    for flip in [false, true] {
        let mut tvs = Tvs::new();
        let outer = tvs.fresh(1);
        let inner = tvs.fresh(3);
        if flip {
            tvs.unify(&Info, &inner, &outer).unwrap();
        } else {
            tvs.unify(&Info, &outer, &inner).unwrap();
        }
        let t = Ty::fun(outer.clone(), inner.clone());
        assert_eq!(tvs.level(var_id(&tvs.resolve(&inner))), 1, "flip={flip}");
        let s = tvs.generalize(&t, 1);
        assert!(s.vars.is_empty(), "flip={flip}");
    }
}

#[test]
fn occurs_check_sees_through_binding_chains() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let b = tvs.fresh(1);
    let c = tvs.fresh(1);
    tvs.unify(&Info, &a, &list(b.clone())).unwrap();
    tvs.unify(&Info, &b, &c).unwrap();
    assert!(matches!(
        tvs.unify(&Info, &c, &a),
        Err(UnifyError::Occurs(..))
    ));
}

#[test]
fn lowering_goes_through_bound_intermediate_variables() {
    let mut tvs = Tvs::new();
    let outer = tvs.fresh(1);
    let m = tvs.fresh(5);
    let n = tvs.fresh(5);
    tvs.unify(&Info, &m, &list(n.clone())).unwrap();
    tvs.unify(&Info, &outer, &m).unwrap();
    assert_eq!(tvs.level(var_id(&n)), 1);
}

#[test]
fn first_order_propagates_behind_bound_variables() {
    let mut tvs = Tvs::new();
    let x = tvs.fresh_with(1, true);
    let y = tvs.fresh(1);
    let z = tvs.fresh(1);
    tvs.unify(&Info, &y, &list(z.clone())).unwrap();
    tvs.unify(&Info, &x, &y).unwrap();
    assert!(tvs.var_first_order(var_id(&z)));
}

#[test]
fn var_var_binds_the_deeper_variable() {
    let mut tvs = Tvs::new();
    let outer = tvs.fresh(1);
    let inner = tvs.fresh(3);
    tvs.unify(&Info, &outer, &inner).unwrap();
    assert_eq!(tvs.resolve(&inner), outer);
    assert_eq!(tvs.resolve(&outer), outer);
}

#[test]
fn refining_binds_skolems_as_local_equations_until_restored() {
    let mut tvs = Tvs::new();
    let t = tvs.fresh_skolem("t");
    let mark = tvs.local_mark();
    tvs.unify_refining(
        &Info,
        &Ty::app("E", vec![t.clone()]),
        &Ty::app("E", vec![Ty::int()]),
        2,
    )
    .unwrap();
    assert_eq!(tvs.zonk(&t), Ty::int());
    // While the equation is in force, ordinary unification sees it.
    tvs.unify(&Info, &t, &Ty::int()).unwrap();
    tvs.restore_local(mark);
    assert_eq!(tvs.zonk(&t), t);
    assert!(matches!(
        tvs.unify(&Info, &t, &Ty::int()),
        Err(UnifyError::Mismatch(..))
    ));
}

#[test]
fn equations_forbid_binding_outer_variables() {
    let mut tvs = Tvs::new();
    let t = tvs.fresh_skolem("t");
    let outer = tvs.fresh(1);
    let mark = tvs.local_mark();
    tvs.unify_refining(&Info, &t, &Ty::int(), 2).unwrap();
    assert_eq!(
        tvs.unify(&Info, &outer, &Ty::int()),
        Err(UnifyError::NeedsAnnotation)
    );
    let inner = tvs.fresh(2);
    tvs.unify(&Info, &inner, &Ty::int()).unwrap();
    tvs.restore_local(mark);
    tvs.unify(&Info, &outer, &Ty::int()).unwrap();
}

#[test]
fn refining_an_outer_variable_needs_an_annotation() {
    let mut tvs = Tvs::new();
    let outer = tvs.fresh(1);
    assert_eq!(
        tvs.unify_refining(
            &Info,
            &Ty::app("E", vec![outer.clone()]),
            &Ty::app("E", vec![Ty::int()]),
            2
        ),
        Err(UnifyError::NeedsAnnotation)
    );
    // The failed refinement added no equation, so the floor is lifted again.
    tvs.unify(&Info, &outer, &Ty::int()).unwrap();
}

#[test]
fn refining_without_equations_lifts_the_floor() {
    let mut tvs = Tvs::new();
    let outer = tvs.fresh(1);
    let inner = tvs.fresh(2);
    tvs.unify_refining(
        &Info,
        &Ty::app("E", vec![outer.clone()]),
        &Ty::app("E", vec![inner]),
        2,
    )
    .unwrap();
    tvs.unify(&Info, &outer, &Ty::int()).unwrap();
}

#[test]
fn existential_skolems_cannot_escape() {
    let mut tvs = Tvs::new();
    let outer = tvs.fresh(1);
    let ex = tvs.fresh_skolem_at("a", 2);
    assert!(matches!(
        tvs.unify(&Info, &outer, &list(ex.clone())),
        Err(UnifyError::Escape(_))
    ));
    let inner = tvs.fresh(2);
    tvs.unify(&Info, &inner, &ex).unwrap();
}

#[test]
fn local_equations_cannot_be_infinite() {
    let mut tvs = Tvs::new();
    let t = tvs.fresh_skolem("t");
    assert!(matches!(
        tvs.unify_refining(&Info, &t, &list(t.clone()), 1),
        Err(UnifyError::SkolemOccurs(_))
    ));
}

#[test]
fn unbound_pattern_skolems_cannot_be_first_order() {
    let mut tvs = Tvs::new();
    let ex = tvs.fresh_skolem_at("a", 2);
    assert_eq!(
        tvs.require_first_order(&Info, &list(ex.clone())),
        Err(UnifyError::NotFirstOrder(ex.clone()))
    );
    let v = tvs.fresh_with(2, true);
    assert_eq!(
        tvs.unify(&Info, &v, &ex),
        Err(UnifyError::NotFirstOrder(ex.clone()))
    );
    // Annotation skolems can still take the flag.
    let t = tvs.fresh_skolem("t");
    tvs.require_first_order(&Info, &t).unwrap();
    assert!(tvs.skolem_first_order(match t {
        Ty::Skolem(id, _) => id,
        _ => unreachable!(),
    }));
}

#[test]
fn bound_pattern_skolems_are_first_order_through_their_equation() {
    let mut tvs = Tvs::new();
    let ex = tvs.fresh_skolem_at("a", 2);
    let mark = tvs.local_mark();
    tvs.unify_refining(&Info, &ex, &Ty::int(), 2).unwrap();
    tvs.require_first_order(&Info, &ex).unwrap();
    tvs.restore_local(mark);
}

#[test]
fn bindings_under_equations_keep_the_equation_applied_type() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh_skolem("a");
    let mark = tvs.local_mark();
    tvs.unify_refining(&Info, &a, &Ty::fun(Ty::int(), Ty::int()), 2)
        .unwrap();
    let v = tvs.fresh(2);
    tvs.unify(&Info, &v, &list(a.clone())).unwrap();
    tvs.restore_local(mark);
    // A deferred check, after the arm: `v` is still `(List (-> Int Int))`.
    assert_eq!(
        tvs.require_first_order(&Info, &v),
        Err(UnifyError::NotFirstOrder(Ty::fun(Ty::int(), Ty::int())))
    );
}

#[test]
fn equations_on_first_order_skolems_propagate_the_flag() {
    let mut tvs = Tvs::new();
    let t = tvs.fresh_skolem("t");
    tvs.require_first_order(&Info, &t).unwrap();
    let alpha = tvs.fresh(2);
    tvs.unify_refining(&Info, &t, &list(alpha.clone()), 2)
        .unwrap();
    assert!(tvs.var_first_order(var_id(&alpha)));
    let f = Ty::fun(Ty::int(), Ty::int());
    assert_eq!(
        tvs.unify(&Info, &alpha, &f),
        Err(UnifyError::NotFirstOrder(f.clone()))
    );
}

#[test]
fn refining_binds_the_deeper_skolem_to_the_shallower() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh_skolem("a");
    let x = tvs.fresh_skolem_at("x", 2);
    tvs.unify_refining(&Info, &a, &x, 2).unwrap();
    assert_eq!(tvs.resolve(&x), a);
    assert_eq!(tvs.resolve(&a), a);
}

#[test]
fn equations_on_first_order_skolems_make_pattern_skolems_first_order() {
    let mut tvs = Tvs::new();
    let t = tvs.fresh_skolem("t");
    tvs.require_first_order(&Info, &t).unwrap();
    let sa = tvs.fresh_skolem_at("a", 2);
    let mark = tvs.local_mark();
    tvs.unify_refining(&Info, &t, &list(sa.clone()), 2).unwrap();
    tvs.require_first_order(&Info, &sa).unwrap();
    tvs.restore_local(mark);
    // A function type is still rejected.
    let u = tvs.fresh_skolem("u");
    tvs.require_first_order(&Info, &u).unwrap();
    assert!(matches!(
        tvs.unify_refining(&Info, &u, &Ty::fun(Ty::int(), Ty::int()), 2),
        Err(UnifyError::NotFirstOrder(_))
    ));
}
