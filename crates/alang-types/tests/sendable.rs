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
        rows: 0,
        task_rows: vec![],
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
    let s = tvs.close_over(&a, &[av], &[]);
    assert!(s.vars[0].sendable);
}

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n";

fn first_code(src: &str) -> Result<(), (String, String)> {
    match check_program(&Env::new(), &parse_program(src).unwrap()) {
        Ok(_) => Ok(()),
        Err(ds) => Err((ds[0].code.clone(), ds[0].message.clone())),
    }
}

#[test]
fn sendable_accept_table() {
    let ok = [
        "(def t (fn () (scope (fn (s) (await (spawn (fn () (+ 1 2)) s))))))",
        "(def t (fn () (scope (fn (s) (let ((xs (Cons 1 (Nil)))) (await (spawn (fn () xs) s)))))))",
        "(def t (fn () (let ((c (chan 1))) (send (fn (x) (+ x 1)) c))))",
        "(def t (fn () (mutex (Some \"x\"))))",
        "(def t (fn (m) (with-mutex (fn (n) (Pair (+ n 1) (array-new 3 n))) m)))",
        "(def t (fn () (timeout 10 (fn () (Ok 1)))))",
        "(def t (fn () (race (fn () 1) (fn () \"x\"))))",
        "(def t (fn () (let ((c (chan 0)) (u (close c))) (recv c))))",
        "(def t (fn () (let ((y (yield))) (scope (fn (s) (cancel (spawn (fn () unit) s)))))))",
        // Bytes is sendable (immutable, like String) and first-order (`eq` accepts it).
        "(def t (fn (b) (mutex (the Bytes b))))",
        "(def t (fn (b) (eq (the Bytes b) b)))",
    ];
    for src in ok {
        let src = format!("{LIST}{src}");
        first_code(&src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    }
}

#[test]
fn sendable_reject_table() {
    let bad = [
        "(def t (fn () (scope (fn (s) (spawn (fn () (ref 0)) s)))))",
        "(def t (fn () (let ((c (chan 1))) (send (array-new 1 0) c))))",
        "(def t (fn () (mutex (ref 1))))",
        "(def t (fn () (timeout 1 (fn () (Some (ref 1))))))",
        "(def t (fn () (race (fn () 1) (fn () (array-new 1 1)))))",
        "(data Box (Box (Ref Int)))\n(def t (fn () (scope (fn (s) (spawn (fn () (Box (ref 1))) s)))))",
        "(def t (fn () (scope (fn (s) (spawn (fn () (fn (x) (ref x))) s)))))",
        "(def fork (fn (s f) (spawn f s)))\n(def t (fn () (scope (fn (s) (fork s (fn () (ref 1)))))))",
        "(def fork : (forall (a) (-> Scope (-> Unit a) (Task a))) (fn (s f) (spawn f s)))\n\
         (def t (fn () (scope (fn (s) (fork s (fn () (ref 1)))))))",
        "(def t (fn () (let ((fork (fn (s f) (spawn f s)))) (scope (fn (s) (fork s (fn () (ref 1))))))))",
        "(def t (fn (m) (with-mutex (fn (n) (Pair (ref 1) unit)) m)))",
    ];
    for src in bad {
        let src = format!("{LIST}{src}");
        match first_code(&src) {
            Err((code, _)) => assert_eq!(code, "type.not_sendable", "{src}"),
            Ok(()) => panic!("accepted: {src}"),
        }
    }
}

#[test]
fn not_sendable_names_the_binding_and_the_culprit() {
    let (_, m) = first_code("(def t (fn () (mutex (ref 1))))").unwrap_err();
    assert_eq!(
        m,
        "`mutex`: (Ref Int) contains `Ref`, so it cannot cross a task boundary"
    );
    let (_, m) = first_code(
        "(def fork (fn (s f) (spawn f s)))\n(def t (fn () (scope (fn (s) (fork s (fn () (array-new 1 1)))))))",
    )
    .unwrap_err();
    assert!(m.starts_with("`fork`: "), "{m}");
}

#[test]
fn concurrency_types_are_not_first_order() {
    let (code, _) = first_code("(def t (fn () (show (chan 1))))").unwrap_err();
    assert_eq!(code, "type.not_first_order");
}

#[test]
fn wrappers_infer_the_flag() {
    let c = check_program(
        &Env::new(),
        &parse_program("(def fork (fn (s f) (spawn f s)))").unwrap(),
    )
    .unwrap();
    assert!(c.defs[0].scheme.vars.iter().any(|v| v.sendable));
}

#[test]
fn a_sendable_skolem_cannot_be_refined_to_an_unsendable_type() {
    let g = "(data (Tag t) (IntTag : (Tag Int)) (RefTag : (Tag (Ref Int))))\n";
    // `mutex x` makes the annotation's `t` sendable, then the RefTag arm equates it with a Ref.
    let wrap = |arms: &str| {
        format!(
            "{g}(def f : (forall (t) (-> (Tag t) t (Mutex t))) \
             (fn (g x) (match g {arms})))"
        )
    };
    let (code, m) = first_code(&wrap("((IntTag) (mutex x)) ((RefTag) (mutex x))")).unwrap_err();
    assert_eq!(code, "type.not_sendable", "{m}");
    // The same wrapper over a type with no Ref equation is fine.
    let ok = "(data (Tag t) (IntTag : (Tag Int)) (BoolTag : (Tag Bool)))\n\
              (def f : (forall (t) (-> (Tag t) t (Mutex t))) \
              (fn (g x) (match g ((IntTag) (mutex x)) ((BoolTag) (mutex x)))))";
    first_code(ok).unwrap();
}

#[test]
fn opaque_types_get_their_own_message() {
    let (code, m) = first_code("(def t (fn () (show (chan 1))))").unwrap_err();
    assert_eq!(code, "type.not_first_order");
    assert!(!m.contains("function"), "{m}");
    assert!(
        m.starts_with("`Chan` values have identity but no structure"),
        "{m}"
    );
}

#[test]
fn sendable_flows_through_recursion_order_failures_and_batches() {
    // Mutually recursive wrappers.
    let (code, m) = first_code(
        "(def f (fn (s g n) (if (< n 1) (spawn g s) (h s g (- n 1)))))\n\
         (def h (fn (s g n) (f s g n)))\n\
         (def t (fn () (scope (fn (s) (f s (fn () (ref 1)) 2)))))",
    )
    .unwrap_err();
    assert_eq!(code, "type.not_sendable", "{m}");
    // A use before the wrapper's definition.
    let (code, _) = first_code(
        "(def t (fn () (scope (fn (s) (fork s (fn () (ref 1)))))))\n\
         (def fork (fn (s f) (spawn f s)))",
    )
    .unwrap_err();
    assert_eq!(code, "type.not_sendable");
    // A failed def does not hide an unrelated violation.
    let ds = check_program(
        &Env::new(),
        &parse_program("(def bad (fn () (+ 1 \"x\")))\n(def t (fn () (mutex (ref 1))))").unwrap(),
    )
    .unwrap_err();
    let codes: Vec<&str> = ds.iter().map(|d| d.code.as_str()).collect();
    assert!(codes.contains(&"type.mismatch"), "{codes:?}");
    assert!(codes.contains(&"type.not_sendable"), "{codes:?}");
    // A wrapper from an earlier batch.
    let first = check_program(
        &Env::new(),
        &parse_program("(def fork (fn (s f) (spawn f s)))").unwrap(),
    )
    .unwrap();
    let ds = check_program(
        &first.env,
        &parse_program("(def t (fn () (scope (fn (s) (fork s (fn () (ref 1)))))))").unwrap(),
    )
    .unwrap_err();
    assert_eq!(ds[0].code, "type.not_sendable");
    assert!(ds[0].message.starts_with("`fork`: "), "{}", ds[0].message);
}

#[test]
fn handles_are_sendable() {
    for src in [
        "(def t (fn () (mutex (chan 1))))",
        "(def t (fn () (scope (fn (s) (send (spawn (fn () 1) s) (chan 1))))))",
    ] {
        first_code(src).unwrap_or_else(|e| panic!("{src}: {e:?}"));
    }
}
