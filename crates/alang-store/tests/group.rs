use alang_store::*;

/// A data type with one constructor `name` whose field is the group member `refers`.
fn member(name: &str, refers: u32) -> HData {
    HData {
        params: 0,
        row_params: 0,
        tag: None,
        options: HOptions::default(),
        ctors: vec![HCtor {
            name: name.into(),
            vars: 0,
            row_vars: 0,
            fields: vec![HTy::Con(TyRef::Local(refers), vec![])],
            result: vec![],
        }],
    }
}

#[test]
fn group_hash_is_independent_of_member_order() {
    // A refers to B and B refers to A, given in both orders.
    let (g1, idx1) = hash_data_group(vec![member("MkA", 1), member("MkB", 0)]);
    let (g2, idx2) = hash_data_group(vec![member("MkB", 1), member("MkA", 0)]);
    assert_eq!(g1.hash, g2.hash);
    assert_eq!(g1.members, g2.members);
    // The member constructed by MkA has the same canonical index either way.
    assert_eq!(idx1[0], idx2[1]);
    assert_eq!(idx1[1], idx2[0]);
    assert_eq!(g1.hash, Hash::of(&g1.bytes));
    assert_eq!(decode_data_group(&g1.bytes).unwrap(), g1.members);
}

#[test]
fn renumbering_follows_the_canonical_order() {
    let (g, idx) = hash_data_group(vec![member("MkA", 1), member("MkB", 0)]);
    // Whatever the order, each member still points at the other one.
    let a = &g.members[idx[0] as usize];
    assert_eq!(a.ctors[0].fields[0], HTy::Con(TyRef::Local(idx[1]), vec![]));
}

#[test]
fn single_member_groups() {
    let (g, idx) = hash_data_group(vec![member("Loop", 0)]);
    assert_eq!(idx, vec![0]);
    assert_eq!(g.members.len(), 1);
    let (t, tidx) = hash_term_group(vec![HDef {
        scheme: HScheme {
            first_order: vec![],
            sendable: vec![],
            rows: 0,
            task_rows: vec![],
            ty: HTy::Con(TyRef::Builtin("Int".into()), vec![]),
        },
        tyvars: vec![],
        effects: vec![],
        body: HCore::Ref {
            target: TermRef::Local(0),
            inst: vec![],
        },
    }]);
    assert_eq!(tidx, vec![0]);
    assert_eq!(t.hash, Hash::of(&encode_term_group(&t.members)));
}
