use alang_store::*;
use alang_syntax::Lit;

fn sample_def() -> HDef {
    HDef {
        scheme: HScheme {
            first_order: vec![true],
            sendable: vec![false],
            rows: 0,
            task_rows: vec![],
            ty: HTy::Fun(
                Box::new(HTy::Gen(0)),
                Box::new(HTy::Row(vec![], vec![], None)),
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
            task_rows: vec![],
            ty: HTy::Con(TyRef::Builtin("Float".into()), vec![]),
        },
        tyvars: vec![],
        effects: vec![],
        body: HCore::Lit(Lit::Float(x)),
    };
    assert_ne!(encode_term_group(&[d(0.0)]), encode_term_group(&[d(-0.0)]));
}

#[test]
fn every_nan_literal_encodes_the_same() {
    let d = |x: f64| HDef {
        scheme: HScheme {
            first_order: vec![],
            sendable: vec![],
            rows: 0,
            task_rows: vec![],
            ty: HTy::Con(TyRef::Builtin("Float".into()), vec![]),
        },
        tyvars: vec![],
        effects: vec![],
        body: HCore::Lit(Lit::Float(x)),
    };
    let canonical = encode_term_group(&[d(f64::NAN)]);
    for bits in [
        0xFFF8_0000_0000_0000u64,
        0x7FF0_0000_0000_0001,
        0x7FF8_0000_0000_0001,
    ] {
        assert_eq!(
            encode_term_group(&[d(f64::from_bits(bits))]),
            canonical,
            "{bits:x}"
        );
    }
    assert_ne!(encode_term_group(&[d(f64::INFINITY)]), canonical);
}

#[test]
fn placeholder_mode_hides_local_indices() {
    let refer = |i: u32| HData {
        params: 0,
        row_params: 0,
        tag: None,
        options: HOptions::default(),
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
        options: HOptions::default(),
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
            task_rows: vec![],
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
            Box::new(HTy::Row(vec![], vec![], None)),
            Box::new(ty),
        );
    }
    let d = HDef {
        scheme: HScheme {
            first_order: vec![false],
            sendable: vec![false],
            rows: 0,
            task_rows: vec![],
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
            task_rows: vec![],
            ty: HTy::Fun(
                Box::new(HTy::Gen(0)),
                Box::new(HTy::Row(vec![], vec![], None)),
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
            vec![],
            Some(Box::new(HTy::RowGen(0))),
        )),
        Box::new(HTy::Con(TyRef::Builtin("Bool".into()), vec![])),
    );
    d.effects = vec!["st".into()];
    let bytes = encode_term_group(std::slice::from_ref(&d));
    assert_eq!(decode_term_group(&bytes).unwrap(), vec![d]);
}

#[test]
fn rows_without_user_labels_encode_as_before() {
    // Pinned bytes: tag 3, one label "io", closed.
    let mut d = sample_def();
    d.scheme.ty = HTy::Fun(
        Box::new(HTy::Gen(0)),
        Box::new(HTy::Row(vec!["io".into()], vec![], None)),
        Box::new(HTy::Gen(0)),
    );
    let mut want = vec![2u8, 0, 0, 0, 0, 0];
    want.extend_from_slice(&[3u8, 1, 0, 0, 0, 2, 0, 0, 0]);
    want.extend_from_slice(b"io");
    want.push(0);
    let bytes = encode_term_group(&[d]);
    assert!(
        bytes.windows(want.len()).any(|w| w == want),
        "{bytes:?} does not contain {want:?}"
    );
}

fn sorted_def(mut d: HDef, ty: &HTy) -> HDef {
    d.scheme.ty = ty.clone();
    d
}

#[test]
fn user_labels_round_trip_and_sort_by_hash() {
    let (h1, h2) = (Hash([1; 32]), Hash([2; 32]));
    let row = HTy::Row(
        vec!["io".into()],
        vec![
            HLabel {
                effect: h2,
                args: vec![],
            },
            HLabel {
                effect: h1,
                args: vec![HTy::Gen(0)],
            },
        ],
        Some(Box::new(HTy::RowGen(0))),
    );
    let def = HDef {
        scheme: HScheme {
            first_order: vec![false],
            sendable: vec![false],
            rows: 1,
            task_rows: vec![0],
            ty: HTy::Fun(Box::new(HTy::Gen(0)), Box::new(row), Box::new(HTy::Gen(0))),
        },
        tyvars: vec![false],
        effects: vec![],
        body: HCore::Lit(Lit::Unit),
    };
    let g = encode_term_group(std::slice::from_ref(&def));
    let back = decode_term_group(&g).unwrap();
    // Encoding canonicalizes the order (by effect hash).
    let HTy::Fun(_, r, _) = &back[0].scheme.ty else {
        panic!()
    };
    let HTy::Row(_, user, _) = &**r else { panic!() };
    assert_eq!(
        user.iter().map(|l| l.effect).collect::<Vec<_>>(),
        vec![h1, h2]
    );
    assert_eq!(back[0].scheme.task_rows, vec![0]);
    // The order labels are given in does not change the bytes.
    assert_eq!(
        encode_term_group(&[sorted_def(def.clone(), &back[0].scheme.ty)]),
        g
    );
    // Task rows are encoded only when present: without them the bytes differ.
    let mut plain = sorted_def(def, &back[0].scheme.ty);
    plain.scheme.task_rows = vec![];
    let p = encode_term_group(std::slice::from_ref(&plain));
    assert_ne!(p, g);
    assert_eq!(decode_term_group(&p).unwrap(), vec![plain]);
}

#[test]
fn op_and_handle_round_trip() {
    let e = Hash([7; 32]);
    let body = HCore::Handle {
        effect: e,
        inst: vec![],
        body: Box::new(HCore::App(
            Box::new(HCore::Op {
                effect: e,
                index: 0,
                inst: vec![],
            }),
            Box::new(HCore::Lit(Lit::Unit)),
        )),
        clauses: vec![HCore::Lam {
            param_ty: HTy::Gen(0),
            body: Box::new(HCore::Var {
                index: 0,
                inst: vec![],
            }),
        }],
        ret: None,
    };
    let def = HDef {
        scheme: HScheme {
            first_order: vec![],
            sendable: vec![],
            rows: 0,
            task_rows: vec![],
            ty: HTy::Gen(0),
        },
        tyvars: vec![],
        effects: vec![],
        body,
    };
    assert_eq!(
        decode_term_group(&encode_term_group(std::slice::from_ref(&def))).unwrap(),
        vec![def.clone()]
    );
    // With a return clause, too.
    let mut with_ret = def;
    if let HCore::Handle { ret, .. } = &mut with_ret.body {
        *ret = Some(Box::new(HCore::Lam {
            param_ty: HTy::Gen(0),
            body: Box::new(HCore::Var {
                index: 0,
                inst: vec![],
            }),
        }));
    }
    assert_eq!(
        decode_term_group(&encode_term_group(std::slice::from_ref(&with_ret))).unwrap(),
        vec![with_ret]
    );
}

#[test]
fn effects_hash_under_their_own_domain() {
    let eff = HEffect {
        params: 1,
        ops: vec![
            HOp {
                name: "get".into(),
                params: vec![],
                result: HTy::Gen(0),
            },
            HOp {
                name: "put".into(),
                params: vec![HTy::Gen(0)],
                result: HTy::Con(TyRef::Builtin("Unit".into()), vec![]),
            },
        ],
    };
    let bytes = encode_effect(&eff);
    assert!(bytes.starts_with(b"alang-effect\0"));
    assert_eq!(decode_effect(&bytes).unwrap(), eff);
    assert!(decode_effect(&bytes[..bytes.len() - 1]).is_err());
    let mut trailing = bytes.clone();
    trailing.push(0);
    assert!(decode_effect(&trailing).is_err());
    assert!(decode_effect(&encode_term_group(&[sample_def()])).is_err());
}

#[test]
fn data_row_parameters_are_a_mask() {
    let d = HData {
        params: 2,
        row_params: 0b10,
        tag: None,
        options: HOptions::default(),
        ctors: vec![],
    };
    assert_eq!(
        decode_data_group(&encode_data_group(std::slice::from_ref(&d))).unwrap(),
        vec![d]
    );
}

// Hand-built bytes for the decoder's refusals. Each negative case has a well-formed twin
// that decodes, so it fails for the reason named.

fn le(n: u32) -> Vec<u8> {
    n.to_le_bytes().to_vec()
}

fn term_bytes(domain: &str, def: &[u8]) -> Vec<u8> {
    let mut b = le(domain.len() as u32);
    b.extend_from_slice(domain.as_bytes());
    b.extend(le(1));
    b.extend_from_slice(def);
    b
}

const UNIT: [u8; 2] = [0, 5];

/// A current-format definition: no flags, `rows` (with any task rows), `ty`, no type
/// parameters or effects, and `body`.
fn def_bytes(rows: &[u8], ty: &[u8], body: &[u8]) -> Vec<u8> {
    let mut b = le(0);
    b.extend_from_slice(rows);
    b.extend_from_slice(ty);
    b.extend(le(0));
    b.extend(le(0));
    b.extend_from_slice(body);
    term_bytes("alang/term-group/v2", &b)
}

/// A v1-domain (pre-rows) definition: no flags, `ty`, no type parameters, `body`.
fn legacy_def_bytes(ty: &[u8], body: &[u8]) -> Vec<u8> {
    let mut b = le(0);
    b.extend_from_slice(ty);
    b.extend(le(0));
    b.extend_from_slice(body);
    term_bytes("alang/term-group/v1", &b)
}

/// A closed tag-5 row with no builtin labels and these user labels (no arguments).
fn user_row(hashes: &[u8]) -> Vec<u8> {
    let mut b = vec![5];
    b.extend(le(0));
    b.extend(le(hashes.len() as u32));
    for h in hashes {
        b.extend([*h; 32]);
        b.extend(le(0));
    }
    b.push(0);
    b
}

fn gen0() -> Vec<u8> {
    let mut b = vec![0];
    b.extend(le(0));
    b
}

fn op(h: u8) -> Vec<u8> {
    let mut b = vec![12];
    b.extend([h; 32]);
    b.extend(le(0));
    b.extend(le(0));
    b
}

fn handle(ret_tag: u8) -> Vec<u8> {
    let mut b = vec![13];
    b.extend([7; 32]);
    b.extend(le(0));
    b.extend(UNIT);
    b.extend(le(0));
    b.push(ret_tag);
    b
}

#[test]
fn the_decoder_refuses_bad_user_labels() {
    assert!(decode_term_group(&def_bytes(&le(0), &user_row(&[1, 2]), &UNIT)).is_ok());
    for (what, hashes) in [
        ("no labels", &[][..]),
        ("unsorted", &[2, 1][..]),
        ("duplicate", &[1, 1][..]),
    ] {
        let bytes = def_bytes(&le(0), &user_row(hashes), &UNIT);
        assert!(decode_term_group(&bytes).is_err(), "{what}");
    }
}

#[test]
fn the_decoder_refuses_bad_task_rows() {
    let rows = |n: u32, list: &[u32]| {
        let mut b = le(n | 1 << 31);
        b.extend(le(list.len() as u32));
        list.iter().for_each(|j| b.extend(le(*j)));
        b
    };
    assert!(decode_term_group(&def_bytes(&rows(2, &[0, 1]), &gen0(), &UNIT)).is_ok());
    for (what, r) in [
        ("empty list", rows(2, &[])),
        ("unsorted", rows(2, &[1, 0])),
        ("out of range", rows(2, &[2])),
    ] {
        assert!(
            decode_term_group(&def_bytes(&r, &gen0(), &UNIT)).is_err(),
            "{what}"
        );
    }
}

#[test]
fn the_decoder_refuses_a_bad_return_clause_tag() {
    assert!(decode_term_group(&def_bytes(&le(0), &gen0(), &handle(0))).is_ok());
    assert!(decode_term_group(&def_bytes(&le(0), &gen0(), &handle(2))).is_err());
}

/// Pre-row (`…/v1`) groups exist only in format-0 images, which every opener refuses before
/// decoding, so the decoder refuses their domain.
#[test]
fn pre_row_groups_are_refused() {
    assert!(decode_term_group(&def_bytes(&le(0), &user_row(&[1]), &UNIT)).is_ok());
    assert!(decode_term_group(&def_bytes(&le(0), &gen0(), &op(1))).is_ok());
    let e = decode_term_group(&legacy_def_bytes(&gen0(), &UNIT)).unwrap_err();
    assert!(
        e.0.contains("unknown group domain alang/term-group/v1"),
        "{e:?}"
    );
}

#[test]
fn the_decoder_refuses_bad_row_parameter_masks() {
    let ctor = |row_vars| HCtor {
        name: "H".into(),
        vars: 0,
        row_vars,
        fields: vec![],
        result: vec![],
    };
    let data = |params, row_params, row_vars| HData {
        params,
        row_params,
        tag: None,
        options: HOptions::default(),
        ctors: vec![ctor(row_vars)],
    };
    let ok = data(2, 0b10, 1);
    assert_eq!(
        decode_data_group(&encode_data_group(std::slice::from_ref(&ok))).unwrap(),
        vec![ok]
    );
    assert!(decode_data_group(&encode_data_group(&[data(1, 0b10, 1)])).is_err());
    assert!(decode_data_group(&encode_data_group(&[data(2, 0b10, 0)])).is_err());
}

#[test]
fn the_decoder_refuses_bad_effects() {
    let op = |name: &str| HOp {
        name: name.into(),
        params: vec![],
        result: HTy::Gen(0),
    };
    let none = HEffect {
        params: 1,
        ops: vec![],
    };
    let twice = HEffect {
        params: 1,
        ops: vec![op("get"), op("get")],
    };
    assert!(decode_effect(&encode_effect(&none)).is_err());
    assert!(decode_effect(&encode_effect(&twice)).is_err());
}

#[test]
fn task_rows_are_encoded_sorted_and_unique() {
    let mut d = sample_def();
    d.scheme.rows = 2;
    d.scheme.task_rows = vec![1, 0, 1];
    let back = decode_term_group(&encode_term_group(&[d])).unwrap();
    assert_eq!(back[0].scheme.task_rows, vec![0, 1]);
}

#[test]
#[should_panic(expected = "too many row variables")]
fn a_row_count_that_collides_with_the_task_row_bit_is_not_encoded() {
    let mut d = sample_def();
    d.scheme.rows = 1 << 31;
    encode_term_group(&[d]);
}

#[test]
fn bytes_literals_round_trip() {
    let d = |b: Vec<u8>| HDef {
        scheme: HScheme {
            first_order: vec![],
            sendable: vec![],
            rows: 0,
            task_rows: vec![],
            ty: HTy::Con(TyRef::Builtin("Bytes".into()), vec![]),
        },
        tyvars: vec![],
        effects: vec![],
        body: HCore::Lit(Lit::Bytes(b)),
    };
    for b in [vec![], vec![0, 255], vec![0; 3]] {
        let bytes = encode_term_group(&[d(b.clone())]);
        assert_eq!(decode_term_group(&bytes).unwrap(), vec![d(b)]);
    }
    assert_ne!(
        encode_term_group(&[d(vec![0])]),
        encode_term_group(&[d(vec![0, 0])])
    );
}

#[test]
fn data_without_options_keeps_its_bytes() {
    // Pinned: a data type's group bytes from before L1 (computed on the base).
    let d = sample_data();
    assert_eq!(
        Hash::of(&encode_data_group(&[d])).to_string(),
        "f553fe002785d2313ff9b7a127bddb93161df8c10db12a488ab77b1647be622b"
    );
    // An empty type records its tag.
    let empty = HData {
        params: 0,
        row_params: 0,
        tag: Some("Void".into()),
        options: HOptions::default(),
        ctors: vec![],
    };
    assert_eq!(
        Hash::of(&encode_data_group(&[empty])).to_string(),
        "5663dee1e6e57996916467fe872a5193b3fa76b232c86c2059ea9b305c0d16a6"
    );
}

#[test]
fn data_options_round_trip_and_change_the_hash() {
    let plain = sample_data();
    let mut opaque = plain.clone();
    opaque.options = HOptions {
        opaque: true,
        generate_via: Some("map-from-list".into()),
        canonical_via: Some("internal.to-list".into()),
    };
    let b = encode_data_group(std::slice::from_ref(&opaque));
    assert_eq!(decode_data_group(&b).unwrap(), vec![opaque.clone()]);
    assert_ne!(Hash::of(&b), Hash::of(&encode_data_group(&[plain])));
    // Each option on its own differs from the others.
    let only = |o: HOptions| {
        Hash::of(&encode_data_group(&[HData {
            options: o,
            ..sample_data()
        }]))
    };
    let hs = [
        only(HOptions {
            opaque: true,
            ..Default::default()
        }),
        only(HOptions {
            generate_via: Some("f".into()),
            ..Default::default()
        }),
        only(HOptions {
            canonical_via: Some("f".into()),
            ..Default::default()
        }),
    ];
    assert!(hs[0] != hs[1] && hs[1] != hs[2] && hs[0] != hs[2]);
    // An empty type with options keeps both its tag and its options.
    let empty = HData {
        params: 0,
        row_params: 0,
        tag: Some("Void".into()),
        ctors: vec![],
        options: HOptions {
            opaque: true,
            ..Default::default()
        },
    };
    let b = encode_data_group(std::slice::from_ref(&empty));
    assert_eq!(decode_data_group(&b).unwrap(), vec![empty]);
}

#[test]
fn data_options_bytes_are_strict() {
    let enc = |d: &HData| encode_data_group(std::slice::from_ref(d));
    let mut d = sample_data();
    d.options.opaque = true;
    let good = enc(&d);
    assert!(decode_data_group(&good).is_ok());
    // The flags byte (tag/options) sits after the domain, the member count, params and
    // row_params; the options byte follows it.
    let plain = enc(&sample_data());
    let at = plain.iter().zip(&good).position(|(a, b)| a != b).unwrap();
    assert_eq!(good[at], 2, "options bit");
    for bad in [4u8, 8, 0x80] {
        let mut b = good.clone();
        b[at] = bad;
        assert!(decode_data_group(&b).is_err(), "flags {bad}");
    }
    for bad in [0u8, 8, 0x40] {
        let mut b = good.clone();
        b[at + 1] = bad;
        assert!(decode_data_group(&b).is_err(), "options {bad}");
    }
}

fn var(index: u32) -> HCore {
    HCore::Var {
        index,
        inst: vec![],
    }
}

/// `letrec f = λ. (f g), g = λ. x0 in (g f)` (LR1): inside each λ, 0 is its parameter, 1 is
/// `g` and 2 is `f`; in the body, 0 is `g` and 1 is `f`. `f` quantifies `Gen(0)`.
fn sample_letrec() -> HCore {
    let lam = |b| HCore::Lam {
        param_ty: HTy::Gen(0),
        body: Box::new(b),
    };
    HCore::LetRec {
        binds: vec![
            HRecBind {
                tparams: vec![0],
                ty: HTy::Gen(0),
                value: lam(HCore::App(Box::new(var(2)), Box::new(var(1)))),
            },
            HRecBind {
                tparams: vec![],
                ty: HTy::Gen(0),
                value: lam(var(0)),
            },
        ],
        body: Box::new(HCore::App(Box::new(var(0)), Box::new(var(1)))),
    }
}

/// `sample_letrec`'s expected bytes: tag 14, the member count, then per member its tparams,
/// type and value, then the body.
fn letrec_bytes() -> Vec<u8> {
    let var = |i: u32| {
        let mut b = vec![1];
        b.extend(le(i));
        b.extend(le(0));
        b
    };
    let lam = |body: Vec<u8>| {
        let mut b = vec![6];
        b.extend(gen0());
        b.extend(body);
        b
    };
    let app = |f: Vec<u8>, a: Vec<u8>| {
        let mut b = vec![5];
        b.extend(f);
        b.extend(a);
        b
    };
    let mut b = vec![14];
    b.extend(le(2));
    b.extend(le(1));
    b.extend(le(0));
    b.extend(gen0());
    b.extend(lam(app(var(2), var(1))));
    b.extend(le(0));
    b.extend(gen0());
    b.extend(lam(var(0)));
    b.extend(app(var(0), var(1)));
    b
}

#[test]
fn letrec_round_trips_under_tag_14() {
    let def = HDef {
        scheme: HScheme {
            first_order: vec![],
            sendable: vec![],
            rows: 0,
            task_rows: vec![],
            ty: HTy::Gen(0),
        },
        tyvars: vec![],
        effects: vec![],
        body: sample_letrec(),
    };
    let bytes = encode_term_group(std::slice::from_ref(&def));
    assert_eq!(bytes, def_bytes(&le(0), &gen0(), &letrec_bytes()));
    assert_eq!(decode_term_group(&bytes).unwrap(), vec![def]);
}

/// A hole (TH1) is expression tag 15: its number, then whether a name follows, then the name.
fn hole(index: u32, name: Option<&str>) -> Vec<u8> {
    let mut b = vec![15];
    b.extend(le(index));
    match name {
        None => b.push(0),
        Some(n) => {
            b.push(1);
            b.extend(le(n.len() as u32));
            b.extend_from_slice(n.as_bytes());
        }
    }
    b
}

#[test]
fn holes_round_trip_and_encode_as_tag_15() {
    let def = |name: Option<&str>| HDef {
        scheme: HScheme {
            first_order: vec![],
            sendable: vec![],
            rows: 0,
            task_rows: vec![],
            ty: HTy::Gen(0),
        },
        tyvars: vec![],
        effects: vec![],
        body: HCore::Hole {
            name: name.map(str::to_string),
            index: 2,
        },
    };
    for name in [None, Some("acc")] {
        let d = def(name);
        let bytes = encode_term_group(std::slice::from_ref(&d));
        assert_eq!(bytes, def_bytes(&le(0), &gen0(), &hole(2, name)));
        assert_eq!(decode_term_group(&bytes).unwrap(), vec![d]);
    }
    // A bad name flag is refused.
    let mut bad = hole(2, None);
    bad[5] = 2;
    assert!(decode_term_group(&def_bytes(&le(0), &gen0(), &bad)).is_err());
}
