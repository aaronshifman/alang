#![allow(clippy::result_large_err)]

use alang_syntax::parse_program;
use alang_types::*;

/// `Cell` stands for a data type that holds a Ref.
struct Info;

impl ConInfo for Info {
    fn con_first_order(&self, _: &str) -> bool {
        true
    }
    fn con_sendable(&self, name: &str) -> bool {
        name != "Cell"
    }
}

/// A fresh variable that must be sendable, as if `spawn`'s `a` had just been instantiated.
fn sendable_var(tvs: &mut Tvs) -> Ty {
    let s = Scheme {
        vars: vec![SchemeVar {
            name: "a".into(),
            first_order: false,
            sendable: true,
        }],
        ty: Ty::Gen(0),
    };
    tvs.instantiate_from(&s, 1, "spawn").0
}

#[test]
fn sendable_variables_reject_ref_and_array_anywhere() {
    let r = || Ty::app("Ref", vec![Ty::int()]);
    let bad = [
        (r(), "Ref"),
        (
            Ty::app("List", vec![Ty::app("Array", vec![Ty::int()])]),
            "Array",
        ),
        (Ty::fun(Ty::int(), r()), "Ref"),
        (Ty::con("Cell"), "Cell"),
    ];
    for (t, want) in bad {
        let mut tvs = Tvs::new();
        let a = sendable_var(&mut tvs);
        match tvs.unify(&Info, &a, &t) {
            Err(UnifyError::NotSendable {
                origin, culprit, ..
            }) => {
                assert_eq!(origin, "spawn");
                assert_eq!(culprit, want);
            }
            other => panic!("{t:?}: {other:?}"),
        }
    }
}

#[test]
fn sendable_variables_accept_functions_and_immutable_data() {
    for t in [
        Ty::int(),
        Ty::fun(Ty::int(), Ty::string()),
        Ty::app("List", vec![Ty::int()]),
        Ty::app("Task", vec![Ty::int()]),
    ] {
        let mut tvs = Tvs::new();
        let a = sendable_var(&mut tvs);
        tvs.unify(&Info, &a, &t)
            .unwrap_or_else(|e| panic!("{t:?}: {e:?}"));
    }
}

#[test]
fn the_flag_spreads_to_the_variables_it_is_bound_to() {
    let mut tvs = Tvs::new();
    let a = sendable_var(&mut tvs);
    let b = tvs.fresh(1);
    tvs.unify(&Info, &a, &Ty::app("List", vec![b.clone()]))
        .unwrap();
    let Ty::Var(bv) = b else { unreachable!() };
    assert!(tvs.var_sendable(bv));
    let e = tvs
        .unify(&Info, &b, &Ty::app("Array", vec![Ty::int()]))
        .unwrap_err();
    assert!(
        matches!(e, UnifyError::NotSendable { ref origin, .. } if origin == "spawn"),
        "{e:?}"
    );
}

#[test]
fn data_types_holding_refs_are_not_sendable() {
    let src = "(data Box (Box (Ref Int)))\n(data (Wrap a) (Wrap a))\n(data Deep (Deep (Wrap Box)))\n\
               (data (List a) (Nil) (Cons a (List a)))\n(data Fun (Fun (-> Int (Array Int))))";
    let c = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap();
    assert!(!c.env.con_sendable("Box"));
    assert!(c.env.con_sendable("Wrap"));
    assert!(!c.env.con_sendable("Deep"));
    assert!(c.env.con_sendable("List"), "recursion assumes sendable");
    assert!(!c.env.con_sendable("Fun"), "function fields count too");
    assert!(c.env.con_sendable("Option"));
}

#[test]
fn require_sendable_fails_cleanly_and_flags_on_success() {
    let mut tvs = Tvs::new();
    let b = tvs.fresh(1);
    let bad = Ty::app("Pair", vec![b.clone(), Ty::app("Ref", vec![Ty::int()])]);
    let e = tvs.require_sendable(&Info, &bad, "spawn").unwrap_err();
    assert!(matches!(e, UnifyError::NotSendable { ref culprit, .. } if culprit == "Ref"));
    let Ty::Var(bv) = b.clone() else {
        unreachable!()
    };
    assert!(!tvs.var_sendable(bv), "nothing flagged on failure");

    tvs.require_sendable(&Info, &Ty::app("Pair", vec![b.clone(), Ty::int()]), "fork")
        .unwrap();
    assert!(tvs.var_sendable(bv));
    let e = tvs
        .unify(&Info, &b, &Ty::app("Ref", vec![Ty::int()]))
        .unwrap_err();
    assert!(
        matches!(e, UnifyError::NotSendable { ref origin, .. } if origin == "fork"),
        "{e:?}"
    );
}

#[test]
fn mutual_recursion_and_nested_arguments() {
    let src = "(data A (A B))\n(data B (B A) (R (Ref Int)))\n(data (Wrap a) (Wrap a))\n\
               (data Holder (Holder (Wrap (Ref Int))))";
    let c = check_program(&Env::new(), &parse_program(src).unwrap()).unwrap();
    assert!(!c.env.con_sendable("A"));
    assert!(!c.env.con_sendable("B"));
    assert!(!c.env.con_sendable("Holder"));
}

#[test]
fn close_over_carries_the_flag() {
    let mut tvs = Tvs::new();
    let a = sendable_var(&mut tvs);
    let Ty::Var(av) = a.clone() else {
        unreachable!()
    };
    let s = tvs.close_over(&a, &[av]);
    assert!(s.vars[0].sendable);
}
