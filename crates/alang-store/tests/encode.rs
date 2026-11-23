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
        tag: None,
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

fn sample_data() -> HData {
    HData {
        params: 1,
        tag: None,
        ctors: vec![
            HCtor {
                name: "Nil".into(),
                vars: 1,
                fields: vec![],
                result: vec![HTy::Gen(0)],
            },
            HCtor {
                name: "Cons".into(),
                vars: 1,
                fields: vec![HTy::Gen(0), HTy::Con(TyRef::Local(0), vec![HTy::Gen(0)])],
                result: vec![HTy::Gen(0)],
            },
        ],
    }
}

#[test]
fn decoding_inverts_encoding() {
    let data = vec![sample_data()];
    assert_eq!(decode_data_group(&encode_data_group(&data)).unwrap(), data);
    let group = Hash::of(b"g");
    let def = HDef {
        scheme: HScheme {
            first_order: vec![],
            ty: HTy::Con(TyRef::Data { group, index: 0 }, vec![]),
        },
        tyvars: vec![false, true],
        body: HCore::Let {
            tparams: vec![1],
            value: Box::new(HCore::Match {
                scrut: Box::new(HCore::Lit(Lit::Str("s".into()))),
                scrut_ty: HTy::Con(TyRef::Builtin("String".into()), vec![]),
                arms: vec![
                    (HPat::Lit(Lit::Str("a".into())), HCore::Lit(Lit::Char('λ'))),
                    (
                        HPat::Ctor {
                            ty: TyRef::Data { group, index: 2 },
                            index: 1,
                            fields: vec![HPat::Bind, HPat::Wild],
                        },
                        HCore::Var {
                            index: 0,
                            inst: vec![],
                        },
                    ),
                ],
            }),
            body: Box::new(HCore::If(
                Box::new(HCore::Lit(Lit::Bool(true))),
                Box::new(HCore::Quote(Box::new(HCore::Lit(Lit::Int(-7))))),
                Box::new(HCore::Splice(Box::new(HCore::Ref {
                    target: TermRef::Local(1),
                    inst: vec![],
                }))),
            )),
        },
    };
    let terms = vec![sample_def(), def];
    assert_eq!(
        decode_term_group(&encode_term_group(&terms)).unwrap(),
        terms
    );
}

#[test]
fn decoding_rejects_bad_input() {
    assert!(decode_term_group(b"").is_err());
    assert!(decode_data_group(&encode_term_group(&[sample_def()])).is_err());
    let mut bytes = encode_term_group(&[sample_def()]);
    bytes.push(0);
    assert!(decode_term_group(&bytes).is_err());
    bytes.truncate(bytes.len() - 3);
    assert!(decode_term_group(&bytes).is_err());
}
