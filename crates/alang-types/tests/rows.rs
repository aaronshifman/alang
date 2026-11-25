use alang_types::*;

fn env() -> Env {
    Env::new()
}

fn row(tvs: &Tvs, t: &Ty) -> String {
    tvs.row_text(t, &mut Namer::new())
}

fn show(tvs: &Tvs, t: &Ty) -> String {
    type_text(&tvs.to_surface(t, &mut Namer::new()))
}

fn io_st() -> Labels {
    Labels::IO.union(Labels::ST)
}

#[test]
fn closed_rows_unify_only_when_their_labels_are_equal() {
    let mut tvs = Tvs::new();
    let a = Ty::closed_row(Labels::IO.union(Labels::EXN));
    let b = Ty::closed_row(Labels::EXN.union(Labels::IO));
    assert!(tvs.unify(&env(), &a, &b).is_ok());
    let c = Ty::closed_row(Labels::IO);
    assert!(matches!(
        tvs.unify(&env(), &a, &c),
        Err(UnifyError::EffectMismatch(..))
    ));
}

#[test]
fn an_open_row_absorbs_the_labels_it_lacks() {
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let open = Ty::open_row(Labels::IO, e.clone());
    tvs.unify(&env(), &open, &Ty::closed_row(io_st())).unwrap();
    assert_eq!(row(&tvs, &e), "[st]");
    assert_eq!(row(&tvs, &open), "[io st]");
}

#[test]
fn an_open_row_never_loses_labels() {
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let open = Ty::open_row(io_st(), e);
    assert!(matches!(
        tvs.unify(&env(), &open, &Ty::closed_row(Labels::IO)),
        Err(UnifyError::EffectMismatch(..))
    ));
}

#[test]
fn two_open_rows_end_with_one_shared_tail() {
    let mut tvs = Tvs::new();
    let (e1, e2) = (tvs.fresh_row(1), tvs.fresh_row(1));
    let a = Ty::open_row(Labels::IO, e1);
    let b = Ty::open_row(Labels::ST, e2);
    tvs.unify(&env(), &a, &b).unwrap();
    assert_eq!(row(&tvs, &a), "[io st | e]");
    let mut n = Namer::new();
    assert_eq!(tvs.row_text(&a, &mut n), tvs.row_text(&b, &mut n));
}

#[test]
fn one_tail_with_different_labels_takes_both() {
    // Labels are a set, so [io | e] = [st | e] holds exactly when e has both: e := [io st | e1].
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let a = Ty::open_row(Labels::IO, e.clone());
    let b = Ty::open_row(Labels::ST, e.clone());
    tvs.unify(&env(), &a, &b).unwrap();
    assert_eq!(row(&tvs, &e), "[io st | e]");
    // A rigid tail can't take them.
    let s = tvs.fresh_row_skolem("e");
    assert!(matches!(
        tvs.unify(
            &env(),
            &Ty::open_row(Labels::IO, s.clone()),
            &Ty::open_row(Labels::ST, s)
        ),
        Err(UnifyError::EffectMismatch(..))
    ));
}

#[test]
fn a_rigid_tail_takes_no_labels() {
    let mut tvs = Tvs::new();
    let s = tvs.fresh_row_skolem("e");
    let v = tvs.fresh_row(1);
    assert!(matches!(
        tvs.unify(&env(), &Ty::open_row(Labels::IO, v.clone()), &s),
        Err(UnifyError::EffectMismatch(..))
    ));
    tvs.unify(&env(), &v, &Ty::open_row(Labels::IO, s)).unwrap();
    assert_eq!(row(&tvs, &v), "[io | e]");
}

#[test]
fn function_types_unify_their_rows() {
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let f = Ty::arrow(Ty::int(), Ty::open_row(Labels::IO, e), Ty::int());
    assert!(matches!(
        tvs.unify(&env(), &f, &Ty::fun(Ty::int(), Ty::int())),
        Err(UnifyError::EffectMismatch(..))
    ));
    let v = tvs.fresh_row(1);
    let g = Ty::arrow(Ty::int(), v.clone(), Ty::int());
    let h = Ty::arrow(Ty::int(), Ty::closed_row(Labels::EXN), Ty::int());
    tvs.unify(&env(), &g, &h).unwrap();
    assert_eq!(row(&tvs, &v), "[exn]");
}

#[test]
fn instantiation_opens_closed_rows_on_the_result_spine_only() {
    let mut tvs = Tvs::new();
    let s = Scheme::mono(Ty::arrow(
        Ty::int(),
        Ty::closed_row(Labels::IO),
        Ty::arrow(Ty::int(), Ty::pure_row(), Ty::int()),
    ));
    let (t, _) = tvs.instantiate(&s, 1);
    let want = Ty::arrow(
        Ty::int(),
        Ty::closed_row(io_st()),
        Ty::arrow(Ty::int(), Ty::closed_row(Labels::EXN), Ty::int()),
    );
    tvs.unify(&env(), &t, &want).unwrap();
    // A function argument's row is not opened: its caller relies on it.
    let arg = Scheme::mono(Ty::fun(
        Ty::arrow(Ty::int(), Ty::closed_row(Labels::IO), Ty::int()),
        Ty::int(),
    ));
    let (t, _) = tvs.instantiate(&arg, 1);
    let r = tvs.fresh_row(1);
    let want = Ty::arrow(
        Ty::arrow(Ty::int(), Ty::closed_row(io_st()), Ty::int()),
        r,
        Ty::int(),
    );
    assert!(tvs.unify(&env(), &t, &want).is_err());
}

#[test]
fn row_variables_generalize_and_print_minimally() {
    let mut tvs = Tvs::new();
    let a = tvs.fresh(2);
    let e = tvs.fresh_row(2);
    let s = tvs.generalize(&Ty::arrow(a.clone(), e, a), 1);
    assert_eq!((s.vars.len(), s.rows), (1, 1));
    assert_eq!(type_text(&s.to_surface()), "(forall (a) (-> a a))");
    assert_eq!(
        type_text(&s.to_surface_exact()),
        "(forall (a e) (-> a (! e a)))"
    );
}

#[test]
fn shared_row_variables_are_shown_and_flattening_stops_at_a_row() {
    let mut tvs = Tvs::new();
    let (a, b) = (tvs.fresh(2), tvs.fresh(2));
    let (e, outer) = (tvs.fresh_row(2), tvs.fresh_row(2));
    let list = |t: Ty| Ty::app("List", vec![t]);
    let map = Ty::arrow(
        Ty::arrow(a.clone(), e.clone(), b.clone()),
        outer,
        Ty::arrow(list(a), e, list(b)),
    );
    let s = tvs.generalize(&map, 1);
    assert_eq!(
        type_text(&s.to_surface()),
        "(forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b))))"
    );
    assert_eq!(
        type_text(&s.to_surface_exact()),
        "(forall (a b e e1) (-> (-> a (! e b)) (! e1 (-> (List a) (! e (List b))))))"
    );
    let io_first = Ty::arrow(
        Ty::int(),
        Ty::closed_row(Labels::IO),
        Ty::fun(Ty::int(), Ty::int()),
    );
    assert_eq!(show(&tvs, &io_first), "(-> Int (! [io] (-> Int Int)))");
}

#[test]
fn labels_print_in_canonical_order() {
    let all = Labels::ASYNC.union(Labels::IO).union(Labels::DIV);
    let t = Ty::arrow(Ty::int(), Ty::closed_row(all), Ty::int());
    assert_eq!(show(&Tvs::new(), &t), "(-> Int (! [io div async] Int))");
    assert_eq!(Labels::ALL.names(), vec!["io", "st", "exn", "div", "async"]);
    assert_eq!(Labels::from_name("exn"), Some(Labels::EXN));
    assert_eq!(Labels::from_name("pure"), None);
}

#[test]
fn row_variables_survive_lets_as_type_variables_do() {
    // A row shared by a parameter and the result is shown; one occurring once is elided.
    let src = "(def compose (fn (f g x) (f (g x))))\n(def twice (fn (f x) (f (f x))))";
    let checked = check_program(&Env::new(), &alang_syntax::parse_program(src).unwrap()).unwrap();
    let shown: Vec<String> = checked
        .defs
        .iter()
        .map(|d| type_text(&d.scheme.to_surface()))
        .collect();
    assert_eq!(
        shown,
        vec![
            "(forall (a b c e) (-> (-> a (! e b)) (-> c (! e a)) c (! e b)))",
            "(forall (a e) (-> (-> a (! e a)) a (! e a)))",
        ]
    );
}

// Spec §10, the occurs check. A row holds labels and a tail, never a type, so a row variable can
// only "occur" in a row through its own tail: `e = [io | e]` is the same-tail case, and binds `e`
// to a fresh extension instead of building a cycle. A type variable still may not occur in a
// function type through that function's row.
#[test]
fn the_occurs_check_holds_through_rows() {
    let mut tvs = Tvs::new();
    let e = tvs.fresh_row(1);
    let looped = Ty::open_row(Labels::IO, e.clone());
    tvs.unify(&env(), &e, &looped).unwrap();
    assert_eq!(row(&tvs, &e), "[io | e]");
    assert_eq!(row(&tvs, &looped), "[io | e]");

    let a = tvs.fresh(1);
    let r = tvs.fresh_row(1);
    let f = Ty::arrow(Ty::int(), r, a.clone());
    assert!(matches!(
        tvs.unify(&env(), &a, &f),
        Err(UnifyError::Occurs(..))
    ));
}

fn ul(name: &str, args: Vec<Ty>) -> ULabel {
    ULabel {
        name: name.into(),
        args,
    }
}

fn urow(user: Vec<ULabel>, tail: Option<Ty>) -> Ty {
    Ty::Row(Labels::EMPTY, user, tail.map(Box::new))
}

#[test]
fn same_named_labels_unify_their_arguments() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let r1 = urow(vec![ul("State", vec![a.clone()])], Some(tvs.fresh_row(1)));
    let r2 = urow(vec![ul("State", vec![Ty::int()])], Some(tvs.fresh_row(1)));
    tvs.unify(&env, &r1, &r2).unwrap();
    assert_eq!(tvs.zonk(&a), Ty::int());
    let bad = urow(vec![ul("State", vec![Ty::bool()])], None);
    assert!(matches!(
        tvs.unify(&env, &r1, &bad),
        Err(UnifyError::Mismatch(..))
    ));
}

#[test]
fn a_closed_row_without_the_label_refuses_it() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let open = urow(vec![ul("Log", vec![])], Some(tvs.fresh_row(1)));
    let full = Ty::closed_row(Labels::ALL);
    assert!(matches!(
        tvs.unify(&env, &open, &full),
        Err(UnifyError::EffectMismatch(..))
    ));
}

#[test]
fn open_rows_exchange_user_labels() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let (x, y) = (tvs.fresh_row(1), tvs.fresh_row(1));
    let r1 = Ty::Row(
        Labels::IO,
        vec![ul("Log", vec![])],
        Some(Box::new(x.clone())),
    );
    let r2 = Ty::Row(
        Labels::EMPTY,
        vec![ul("Ask", vec![])],
        Some(Box::new(y.clone())),
    );
    tvs.unify(&env, &r1, &r2).unwrap();
    let (l, user, tail) = tvs.row_parts(&tvs.zonk(&r1));
    assert_eq!(l, Labels::IO);
    assert_eq!(
        user.iter().map(|u| u.name.as_str()).collect::<Vec<_>>(),
        ["Ask", "Log"]
    );
    assert!(tail.is_some());
}

#[test]
fn extend_row_merges_an_existing_label() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let a = tvs.fresh(1);
    let inner = urow(vec![ul("State", vec![Ty::int()])], Some(tvs.fresh_row(1)));
    let r = tvs
        .extend_row(&env, ul("State", vec![a.clone()]), inner)
        .unwrap();
    assert_eq!(tvs.zonk(&a), Ty::int());
    let (_, user, _) = tvs.row_parts(&r);
    assert_eq!(user.len(), 1);
}

#[test]
fn duplicates_in_a_flattened_chain_are_merged_by_unification() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let (a, b) = (tvs.fresh(1), tvs.fresh(1));
    let t = tvs.fresh_row(1);
    let outer = urow(vec![ul("State", vec![a.clone()])], Some(t.clone()));
    // Bind the tail to a row that names State again, as a later unification might.
    let again = urow(vec![ul("State", vec![b.clone()])], Some(tvs.fresh_row(1)));
    tvs.unify(&env, &t, &again).unwrap();
    let concrete = urow(vec![ul("State", vec![Ty::int()])], Some(tvs.fresh_row(1)));
    tvs.unify(&env, &outer, &concrete).unwrap();
    assert_eq!(tvs.zonk(&a), Ty::int());
    assert_eq!(tvs.zonk(&b), Ty::int());
}

#[test]
fn user_labels_print_after_builtins_by_name() {
    let t = Ty::arrow(
        Ty::int(),
        Ty::Row(
            Labels::IO,
            vec![ul("Log", vec![]), ul("State", vec![Ty::int()])],
            None,
        ),
        Ty::int(),
    );
    assert_eq!(
        type_text(&Scheme::mono(t).to_surface()),
        "(-> Int (! [io Log (State Int)] Int))"
    );
}

#[test]
fn occurs_and_levels_see_label_arguments() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let a = tvs.fresh(2);
    let r = urow(vec![ul("State", vec![a.clone()])], None);
    let v = tvs.fresh(1);
    tvs.unify(&env, &v, &Ty::arrow(Ty::int(), r, Ty::int()))
        .unwrap();
    let Ty::Var(id) = a else { panic!() };
    assert_eq!(
        tvs.level(id),
        1,
        "binding lowers the label argument's level"
    );
}

/// `Int -[row]-> Int`.
fn int_fun(row: Ty) -> Ty {
    Ty::arrow(Ty::int(), row, Ty::int())
}

#[test]
fn a_tail_bound_by_label_arguments_is_read_again() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let (rho, tau, sigma) = (tvs.fresh_row(1), tvs.fresh_row(1), tvs.fresh_row(1));
    let a = urow(
        vec![ul(
            "E",
            vec![int_fun(Ty::open_row(Labels::EMPTY, rho.clone()))],
        )],
        Some(rho),
    );
    let g_tau = ul("G", vec![int_fun(Ty::open_row(Labels::EMPTY, tau.clone()))]);
    let b = urow(
        vec![
            ul("E", vec![int_fun(urow(vec![g_tau], Some(tau)))]),
            ul("G", vec![int_fun(Ty::closed_row(Labels::IO))]),
        ],
        Some(sigma),
    );
    // Unifying E's arguments binds ρ, the tail of `a`; the binding must not be lost.
    tvs.unify(&env, &a, &b)
        .expect("the rows unify: E's arguments bind ρ, G's arguments bind τ");
    assert_eq!(tvs.zonk(&a), tvs.zonk(&b));
}

#[test]
fn a_row_variable_in_its_own_label_arguments_is_an_occurs_error() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let (rho, sigma) = (tvs.fresh_row(1), tvs.fresh_row(1));
    let a = Ty::open_row(Labels::EMPTY, rho.clone());
    let b = urow(
        vec![ul("E", vec![int_fun(Ty::open_row(Labels::EMPTY, rho))])],
        Some(sigma),
    );
    assert!(matches!(
        tvs.unify(&env, &a, &b),
        Err(UnifyError::Occurs(..))
    ));
}

#[test]
fn a_skolem_in_a_label_argument_cannot_escape_through_a_row() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let rho = tvs.fresh_row(1);
    let s = tvs.fresh_skolem_at("s", 2);
    let row = urow(vec![ul("E", vec![s])], None);
    assert!(matches!(
        tvs.unify(&env, &rho, &row),
        Err(UnifyError::Escape(..))
    ));
}

#[test]
fn skolem_occurs_follows_a_bound_row_tail() {
    let env = Env::new();
    let mut tvs = Tvs::new();
    let s = tvs.fresh_skolem_at("s", 1);
    let rho = tvs.fresh_row(2);
    tvs.unify(&env, &rho, &urow(vec![ul("E", vec![s.clone()])], None))
        .unwrap();
    let f = int_fun(Ty::open_row(Labels::EMPTY, rho));
    assert!(matches!(
        tvs.unify_refining(&env, &s, &f, 0),
        Err(UnifyError::SkolemOccurs(..))
    ));
}
