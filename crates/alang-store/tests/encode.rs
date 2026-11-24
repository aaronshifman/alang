use alang_store::*;
use alang_syntax::Lit;

fn sample_def() -> HDef {
    HDef {
        scheme: HScheme {
            first_order: vec![true],
            sendable: vec![false],
            rows: 0,
            ty: HTy::Fun(
                Box::new(HTy::Gen(0)),
                Box::new(HTy::Row(vec![], None)),
                Box::new(HTy::Con(TyRef::Builtin("Bool".into()), vec![])),
            ),
        },
        tyvars: vec![true],
        effects: vec![],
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
    assert!(a.starts_with(b"\x13\x00\x00\x00alang/term-group/v2"));
    let mut other = sample_def();
    other.tyvars = vec![false];
    assert_ne!(a, encode_term_group(&[other]));
}

#[test]
fn floats_are_encoded_by_bits() {
    let d = |x: f64| HDef {
        scheme: HScheme {
            first_order: vec![],
            sendable: vec![],
            rows: 0,
            ty: HTy::Con(TyRef::Builtin("Float".into()), vec![]),
        },
        tyvars: vec![],
        effects: vec![],
        body: HCore::Lit(Lit::Float(x)),
    };
    assert_ne!(encode_term_group(&[d(0.0)]), encode_term_group(&[d(-0.0)]));
}

#[test]
fn placeholder_mode_hides_local_indices() {
    let refer = |i: u32| HData {
        params: 0,
        row_params: 0,
        tag: None,
        ctors: vec![HCtor {
            name: "C".into(),
            vars: 0,
            row_vars: 0,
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
        row_params: 0,
        tag: None,
        ctors: vec![
            HCtor {
                name: "Nil".into(),
                vars: 1,
                row_vars: 0,
                fields: vec![],
                result: vec![HTy::Gen(0)],
            },
            HCtor {
                name: "Cons".into(),
                vars: 1,
                row_vars: 0,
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
            sendable: vec![],
            rows: 0,
            ty: HTy::Con(TyRef::Data { group, index: 0 }, vec![]),
        },
        tyvars: vec![false, true],
        effects: vec![],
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
    on_big_stack(move || assert!(decode_term_group(&bytes).is_err()));
}

/// Unoptimized decoder frames are ~2 KiB per nesting level, so the default 2 MiB test-thread
/// stack cannot hold `MAX_DEPTH` levels; give the decoder room like a real caller would.
fn on_big_stack(f: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(f)
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn deeply_nested_input_is_an_error_not_a_stack_overflow() {
    let mut header = encode_term_group(&[]);
    header.truncate(header.len() - 4); // drop the member count
    let mut bytes = header;
    bytes.extend(1u32.to_le_bytes()); // one member
    bytes.extend(0u32.to_le_bytes()); // first_order: empty
    bytes.extend(std::iter::repeat_n(0x02u8, 100_000)); // Fun, Fun, ...
    bytes.extend([0xffu8; 16]); // garbage
    on_big_stack(move || assert!(decode_term_group(&bytes).is_err()));
}

#[test]
fn legitimately_deep_values_round_trip() {
    let mut ty = HTy::Gen(0);
    for _ in 0..1000 {
        ty = HTy::Fun(
            Box::new(HTy::Gen(0)),
            Box::new(HTy::Row(vec![], None)),
            Box::new(ty),
        );
    }
    let d = HDef {
        scheme: HScheme {
            first_order: vec![false],
            sendable: vec![false],
            rows: 0,
            ty,
        },
        tyvars: vec![],
        effects: vec![],
        body: HCore::Lit(Lit::Unit),
    };
    let bytes = encode_term_group(std::slice::from_ref(&d));
    on_big_stack(move || assert_eq!(decode_term_group(&bytes).unwrap(), vec![d]));
}

#[test]
fn sendable_flags_round_trip_and_leave_old_encodings_alone() {
    let def = |sendable: Vec<bool>| HDef {
        scheme: HScheme {
            first_order: vec![true, false],
            sendable,
            rows: 0,
            ty: HTy::Fun(
                Box::new(HTy::Gen(0)),
                Box::new(HTy::Row(vec![], None)),
                Box::new(HTy::Gen(1)),
            ),
        },
        tyvars: vec![],
        effects: vec![],
        body: HCore::Lit(Lit::Unit),
    };
    let plain = encode_term_group(&[def(vec![false, false])]);
    let flagged = encode_term_group(&[def(vec![false, true])]);
    assert_ne!(plain, flagged);
    // Without sendable variables the flag bytes are the old bools: 1 then 0.
    let at = plain.windows(4 + 2).position(|w| w == [2, 0, 0, 0, 1, 0]);
    assert!(at.is_some(), "{plain:?}");
    assert_eq!(
        decode_term_group(&flagged).unwrap()[0],
        def(vec![false, true])
    );
}

#[test]
fn rows_round_trip() {
    let mut d = sample_def();
    d.scheme.rows = 1;
    d.scheme.ty = HTy::Fun(
        Box::new(HTy::Gen(0)),
        Box::new(HTy::Row(
            vec!["io".into(), "exn".into()],
            Some(Box::new(HTy::RowGen(0))),
        )),
        Box::new(HTy::Con(TyRef::Builtin("Bool".into()), vec![])),
    );
    d.effects = vec!["st".into()];
    let bytes = encode_term_group(std::slice::from_ref(&d));
    assert_eq!(decode_term_group(&bytes).unwrap(), vec![d]);
}
