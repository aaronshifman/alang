//! References between stored members, read from the hashed IR, and normalization for comparing
//! a member's old and new versions.

use std::collections::{BTreeSet, HashMap};

use crate::db::MemberRef;
use crate::hash::Hash;
use crate::hir::*;

fn data_ref(r: &TyRef, group: Hash) -> Option<MemberRef> {
    match r {
        TyRef::Data { group, index } => Some(MemberRef {
            hash: *group,
            idx: *index,
        }),
        TyRef::Local(i) => Some(MemberRef {
            hash: group,
            idx: *i,
        }),
        TyRef::Builtin(_) => None,
    }
}

pub(crate) fn ty_refs(t: &HTy, group: Hash, out: &mut BTreeSet<MemberRef>) {
    match t {
        HTy::Gen(_) | HTy::RowGen(_) => {}
        HTy::Con(r, args) => {
            out.extend(data_ref(r, group));
            args.iter().for_each(|a| ty_refs(a, group, out));
        }
        HTy::Fun(a, e, r) => {
            ty_refs(a, group, out);
            ty_refs(e, group, out);
            ty_refs(r, group, out);
        }
        HTy::Row(_, tail) => {
            if let Some(t) = tail {
                ty_refs(t, group, out);
            }
        }
    }
}

/// The data types a data type refers to (in-group references resolved against `group`).
pub(crate) fn data_refs(d: &HData, group: Hash) -> BTreeSet<MemberRef> {
    let mut out = BTreeSet::new();
    for c in &d.ctors {
        c.fields
            .iter()
            .chain(&c.result)
            .for_each(|t| ty_refs(t, group, &mut out));
    }
    out
}

/// Every member a definition refers to: definitions, and data types in any of its types.
pub(crate) fn term_refs(d: &HDef, group: Hash) -> BTreeSet<MemberRef> {
    let mut out = BTreeSet::new();
    ty_refs(&d.scheme.ty, group, &mut out);
    core_refs(&d.body, group, &mut out);
    out
}

fn tys_refs(ts: &[HTy], group: Hash, out: &mut BTreeSet<MemberRef>) {
    ts.iter().for_each(|t| ty_refs(t, group, out));
}

fn core_refs(c: &HCore, group: Hash, out: &mut BTreeSet<MemberRef>) {
    match c {
        HCore::Lit(_) => {}
        HCore::Var { inst, .. } | HCore::Builtin { inst, .. } => tys_refs(inst, group, out),
        HCore::Ref { target, inst } => {
            out.insert(match target {
                TermRef::Def { group, index } => MemberRef {
                    hash: *group,
                    idx: *index,
                },
                TermRef::Local(i) => MemberRef {
                    hash: group,
                    idx: *i,
                },
            });
            tys_refs(inst, group, out);
        }
        HCore::Ctor { ty, inst, args, .. } => {
            out.extend(data_ref(ty, group));
            tys_refs(inst, group, out);
            args.iter().for_each(|a| core_refs(a, group, out));
        }
        HCore::App(a, b) => {
            core_refs(a, group, out);
            core_refs(b, group, out);
        }
        HCore::Lam { param_ty, body } => {
            ty_refs(param_ty, group, out);
            core_refs(body, group, out);
        }
        HCore::Let { value, body, .. } => {
            core_refs(value, group, out);
            core_refs(body, group, out);
        }
        HCore::If(a, b, c) => {
            core_refs(a, group, out);
            core_refs(b, group, out);
            core_refs(c, group, out);
        }
        HCore::Match {
            scrut,
            scrut_ty,
            arms,
        } => {
            core_refs(scrut, group, out);
            ty_refs(scrut_ty, group, out);
            for (p, b) in arms {
                pat_refs(p, group, out);
                core_refs(b, group, out);
            }
        }
        HCore::Quote(e) | HCore::Splice(e) => core_refs(e, group, out),
    }
}

fn pat_refs(p: &HPat, group: Hash, out: &mut BTreeSet<MemberRef>) {
    if let HPat::Ctor { ty, fields, .. } = p {
        out.extend(data_ref(ty, group));
        fields.iter().for_each(|f| pat_refs(f, group, out));
    }
}

/// Makes in-group type references absolute (`Local(i)` → `group`'s member `i`) and applies `map`
/// (old member → new member), so that two versions can be compared.
pub(crate) fn normalize_ty(t: &HTy, group: Hash, map: &HashMap<MemberRef, MemberRef>) -> HTy {
    match t {
        HTy::Gen(i) => HTy::Gen(*i),
        HTy::RowGen(i) => HTy::RowGen(*i),
        HTy::Fun(a, e, r) => HTy::Fun(
            Box::new(normalize_ty(a, group, map)),
            Box::new(normalize_ty(e, group, map)),
            Box::new(normalize_ty(r, group, map)),
        ),
        HTy::Row(ls, tail) => HTy::Row(
            ls.clone(),
            tail.as_ref().map(|t| Box::new(normalize_ty(t, group, map))),
        ),
        HTy::Con(r, args) => {
            let r = match data_ref(r, group) {
                Some(m) => {
                    let m = map.get(&m).copied().unwrap_or(m);
                    TyRef::Data {
                        group: m.hash,
                        index: m.idx,
                    }
                }
                None => r.clone(),
            };
            HTy::Con(
                r,
                args.iter().map(|a| normalize_ty(a, group, map)).collect(),
            )
        }
    }
}

pub(crate) fn normalize_data(d: &HData, group: Hash, map: &HashMap<MemberRef, MemberRef>) -> HData {
    HData {
        params: d.params,
        row_params: d.row_params,
        tag: d.tag.clone(),
        ctors: d
            .ctors
            .iter()
            .map(|c| HCtor {
                name: c.name.clone(),
                vars: c.vars,
                row_vars: c.row_vars,
                fields: c
                    .fields
                    .iter()
                    .map(|t| normalize_ty(t, group, map))
                    .collect(),
                result: c
                    .result
                    .iter()
                    .map(|t| normalize_ty(t, group, map))
                    .collect(),
            })
            .collect(),
    }
}

pub(crate) fn normalize_scheme(
    s: &HScheme,
    group: Hash,
    map: &HashMap<MemberRef, MemberRef>,
) -> HScheme {
    HScheme {
        first_order: s.first_order.clone(),
        sendable: s.sendable.clone(),
        rows: s.rows,
        ty: normalize_ty(&s.ty, group, map),
    }
}

/// `s` with every row made the closed empty row, and no row variables: two schemes that
/// differ only in effects erase to the same thing.
pub(crate) fn erase_rows(s: &HScheme) -> HScheme {
    fn erase(t: &HTy) -> HTy {
        match t {
            HTy::Gen(i) => HTy::Gen(*i),
            HTy::RowGen(_) | HTy::Row(..) => HTy::Row(vec![], None),
            HTy::Fun(a, _, r) => HTy::Fun(
                Box::new(erase(a)),
                Box::new(HTy::Row(vec![], None)),
                Box::new(erase(r)),
            ),
            HTy::Con(r, args) => HTy::Con(r.clone(), args.iter().map(erase).collect()),
        }
    }
    HScheme {
        first_order: s.first_order.clone(),
        sendable: s.sendable.clone(),
        rows: 0,
        ty: erase(&s.ty),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn con(r: TyRef) -> HTy {
        HTy::Con(r, vec![])
    }

    #[test]
    fn collects_type_and_term_references() {
        let g = Hash([9; 32]);
        let other = Hash([7; 32]);
        let def = HDef {
            scheme: HScheme {
                first_order: vec![],
                sendable: vec![],
                rows: 0,
                ty: con(TyRef::Data {
                    group: other,
                    index: 2,
                }),
            },
            tyvars: vec![],
            effects: vec![],
            body: HCore::App(
                Box::new(HCore::Ref {
                    target: TermRef::Local(1),
                    inst: vec![],
                }),
                Box::new(HCore::Ref {
                    target: TermRef::Def {
                        group: other,
                        index: 0,
                    },
                    inst: vec![],
                }),
            ),
        };
        let refs: Vec<MemberRef> = term_refs(&def, g).into_iter().collect();
        assert_eq!(
            refs,
            vec![
                MemberRef {
                    hash: other,
                    idx: 0
                },
                MemberRef {
                    hash: other,
                    idx: 2
                },
                MemberRef { hash: g, idx: 1 }
            ]
        );
    }

    #[test]
    fn normalization_makes_versions_comparable() {
        let old = Hash([1; 32]);
        let new = Hash([2; 32]);
        let map: HashMap<MemberRef, MemberRef> = [(
            MemberRef { hash: old, idx: 0 },
            MemberRef { hash: new, idx: 0 },
        )]
        .into_iter()
        .collect();
        let a = normalize_ty(
            &con(TyRef::Data {
                group: old,
                index: 0,
            }),
            Hash([0; 32]),
            &map,
        );
        let b = normalize_ty(&con(TyRef::Local(0)), new, &map);
        assert_eq!(a, b);
        let builtin = con(TyRef::Builtin("Int".into()));
        assert_eq!(normalize_ty(&builtin, old, &map), builtin);
    }
}
