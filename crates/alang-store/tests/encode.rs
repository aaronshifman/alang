use alang_store::*;
use alang_syntax::Lit;

fn sample_def() -> HDef {
    HDef {
        scheme: HScheme {
            first_order: vec![true],
            ty: HTy::Fun(
                Box::new(HTy::Gen(0)),
                Box::new(HTy::Con(TyRef::Builtin("Bool".into()), vec![])),
            ),
        },
        tyvars: vec![true],
        body: HCore::Lam {
            param_ty: HTy::Gen(0),
            body: Box::new(HCore::App(
                Box::new(HCore::Builtin {
                    name: "eq".into(),
                    inst: vec![HTy::Gen(0)],
                }),
                Box::new(HCore::Var {
                    index: 0,
                    inst: vec![],
                }),
            )),
        },
    }
}

#[test]
fn encoding_is_deterministic_and_distinguishes_values() {
    let a = encode_term_group(&[sample_def()]);
    assert_eq!(a, encode_term_group(&[sample_def()]));
    assert!(a.starts_with(b"\x13\x00\x00\x00alang/term-group/v1"));
    let mut other = sample_def();
    other.tyvars = vec![false];
    assert_ne!(a, encode_term_group(&[other]));
}

#[test]
fn floats_are_encoded_by_bits() {
    let d = |x: f64| HDef {
        scheme: HScheme {
            first_order: vec![],
            ty: HTy::Con(TyRef::Builtin("Float".into()), vec![]),
        },
        tyvars: vec![],
        body: HCore::Lit(Lit::Float(x)),
    };
    assert_ne!(encode_term_group(&[d(0.0)]), encode_term_group(&[d(-0.0)]));
}

#[test]
fn placeholder_mode_hides_local_indices() {
    let refer = |i: u32| HData {
        params: 0,
        ctors: vec![HCtor {
            name: "C".into(),
            vars: 0,
            fields: vec![HTy::Con(TyRef::Local(i), vec![])],
            result: vec![],
        }],
    };
    assert_ne!(
        encode_data_group(&[refer(0)]),
        encode_data_group(&[refer(1)])
    );
    assert_eq!(encode_data_shape(&refer(0)), encode_data_shape(&refer(1)));
}
