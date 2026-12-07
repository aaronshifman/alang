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

/// What a member refers to: data types and definitions (`members`), and effects by hash
/// (`effects`; an effect's member is index 0 of its own group).
#[derive(Debug, Default)]
pub(crate) struct Refs {
    pub members: BTreeSet<MemberRef>,
    pub effects: BTreeSet<Hash>,
    /// Whether to collect `effects` at all: most callers want only members.
    want_effects: bool,
}

impl Refs {
    fn with_effects() -> Refs {
        Refs {
            want_effects: true,
            ..Refs::default()
        }
    }

    fn effect(&mut self, h: Hash) {
        if self.want_effects {
            self.effects.insert(h);
        }
    }
}

/// The data types `t` refers to (in-group references resolved against `group`).
pub(crate) fn ty_refs(t: &HTy, group: Hash, out: &mut BTreeSet<MemberRef>) {
    let mut r = Refs {
        members: std::mem::take(out),
        ..Refs::default()
    };
    ty_walk(t, group, &mut r);
    *out = r.members;
}

fn ty_walk(t: &HTy, group: Hash, out: &mut Refs) {
    match t {
        HTy::Gen(_) | HTy::RowGen(_) => {}
        HTy::Con(r, args) => {
            out.members.extend(data_ref(r, group));
            args.iter().for_each(|a| ty_walk(a, group, out));
        }
        HTy::Fun(a, e, r) => {
            ty_walk(a, group, out);
            ty_walk(e, group, out);
            ty_walk(r, group, out);
        }
        HTy::Row(_, user, tail) => {
            for l in user {
                out.effect(l.effect);
                tys_walk(&l.args, group, out);
            }
            if let Some(t) = tail {
                ty_walk(t, group, out);
            }
        }
    }
}

fn data_walk(d: &HData, group: Hash, mut out: Refs) -> Refs {
    for c in &d.ctors {
        c.fields
            .iter()
            .chain(&c.result)
            .for_each(|t| ty_walk(t, group, &mut out));
    }
    out
}

fn term_walk(d: &HDef, group: Hash, mut out: Refs) -> Refs {
    ty_walk(&d.scheme.ty, group, &mut out);
    core_refs(&d.body, group, &mut out);
    out
}

/// The data types a data type refers to (in-group references resolved against `group`).
pub(crate) fn data_refs(d: &HData, group: Hash) -> BTreeSet<MemberRef> {
    data_walk(d, group, Refs::default()).members
}

/// Every member a definition refers to: definitions, and data types in any of its types.
pub(crate) fn term_refs(d: &HDef, group: Hash) -> BTreeSet<MemberRef> {
    term_walk(d, group, Refs::default()).members
}

/// An effect's one member: index 0 of its own group (H11). Dependencies on an effect are on it.
pub(crate) fn effect_member(hash: Hash) -> MemberRef {
    MemberRef { hash, idx: 0 }
}

/// The effects a type mentions (in-group references resolved against `group`).
pub(crate) fn ty_effect_refs(t: &HTy, group: Hash) -> BTreeSet<Hash> {
    let mut out = Refs::with_effects();
    ty_walk(t, group, &mut out);
    out.effects
}

/// The effects a data type's fields mention (H13).
pub(crate) fn data_effect_refs(d: &HData, group: Hash) -> BTreeSet<Hash> {
    data_walk(d, group, Refs::with_effects()).effects
}

/// The effects a definition performs, handles or mentions in its types (H13).
pub(crate) fn term_effect_refs(d: &HDef, group: Hash) -> BTreeSet<Hash> {
    term_walk(d, group, Refs::with_effects()).effects
}

/// What an effect's operations mention: data types and other effects (H13). An effect is its
/// own group, so nothing in it is `Local`.
pub(crate) fn effect_refs(e: &HEffect, group: Hash) -> Refs {
    let mut out = Refs::with_effects();
    for o in &e.ops {
        tys_walk(&o.params, group, &mut out);
        ty_walk(&o.result, group, &mut out);
    }
    out
}

fn tys_walk(ts: &[HTy], group: Hash, out: &mut Refs) {
    ts.iter().for_each(|t| ty_walk(t, group, out));
}

fn core_refs(c: &HCore, group: Hash, out: &mut Refs) {
    match c {
        HCore::Lit(_) | HCore::Hole { .. } => {}
        HCore::Var { inst, .. } | HCore::Builtin { inst, .. } => tys_walk(inst, group, out),
        HCore::Ref { target, inst } => {
            out.members.insert(match target {
                TermRef::Def { group, index } => MemberRef {
                    hash: *group,
                    idx: *index,
                },
                TermRef::Local(i) => MemberRef {
                    hash: group,
                    idx: *i,
                },
            });
            tys_walk(inst, group, out);
        }
        HCore::Ctor { ty, inst, args, .. } => {
            out.members.extend(data_ref(ty, group));
            tys_walk(inst, group, out);
            args.iter().for_each(|a| core_refs(a, group, out));
        }
        HCore::App(a, b) => {
            core_refs(a, group, out);
            core_refs(b, group, out);
        }
        HCore::Lam { param_ty, body } => {
            ty_walk(param_ty, group, out);
            core_refs(body, group, out);
        }
        HCore::Let { value, body, .. } => {
            core_refs(value, group, out);
            core_refs(body, group, out);
        }
        HCore::LetRec { binds, body } => {
            for b in binds {
                ty_walk(&b.ty, group, out);
                core_refs(&b.value, group, out);
            }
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
            ty_walk(scrut_ty, group, out);
            for (p, b) in arms {
                pat_refs(p, group, out);
                core_refs(b, group, out);
            }
        }
        HCore::Quote(e) | HCore::Splice(e) => core_refs(e, group, out),
        HCore::Op { effect, inst, .. } => {
            out.effect(*effect);
            tys_walk(inst, group, out);
        }
        HCore::Handle {
            effect,
            inst,
            body,
            clauses,
            ret,
        } => {
            out.effect(*effect);
            tys_walk(inst, group, out);
            core_refs(body, group, out);
            clauses.iter().for_each(|c| core_refs(c, group, out));
            if let Some(r) = ret {
                core_refs(r, group, out);
            }
        }
    }
}

fn pat_refs(p: &HPat, group: Hash, out: &mut Refs) {
    if let HPat::Ctor { ty, fields, .. } = p {
        out.members.extend(data_ref(ty, group));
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
        // An effect is member 0 of its own group; `map` may move it to a new version.
        HTy::Row(ls, user, tail) => {
            // Two labels that `map` makes one effect merge when their arguments agree (H25),
            // wherever they are in the row (`HTy` isn't `Ord`, so not by sorting). Ones that
            // don't are both kept: this function has no error path, and its result is only
            // compared, never encoded, so the old and new versions then compare unequal and the
            // change is treated as a real one.
            let mut merged: Vec<HLabel> = Vec::new();
            for l in user {
                let l = HLabel {
                    effect: map
                        .get(&MemberRef {
                            hash: l.effect,
                            idx: 0,
                        })
                        .map_or(l.effect, |m| m.hash),
                    args: l.args.iter().map(|a| normalize_ty(a, group, map)).collect(),
                };
                if !merged.contains(&l) {
                    merged.push(l);
                }
            }
            merged.sort_by_key(|l| l.effect);
            let user = merged;
            HTy::Row(
                ls.clone(),
                user,
                tail.as_ref().map(|t| Box::new(normalize_ty(t, group, map))),
            )
        }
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
        options: d.options.clone(),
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

/// `e` (stored as group `group`) with its references normalized as `normalize_ty` does.
pub(crate) fn normalize_effect(
    e: &HEffect,
    group: Hash,
    map: &HashMap<MemberRef, MemberRef>,
) -> HEffect {
    HEffect {
        params: e.params,
        ops: e
            .ops
            .iter()
            .map(|o| HOp {
                name: o.name.clone(),
                params: o
                    .params
                    .iter()
                    .map(|t| normalize_ty(t, group, map))
                    .collect(),
                result: normalize_ty(&o.result, group, map),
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
        task_rows: s.task_rows.clone(),
        ty: normalize_ty(&s.ty, group, map),
    }
}

/// `s` with every row made the closed empty row, and no row variables: two schemes that
/// differ only in effects erase to the same thing.
pub(crate) fn erase_rows(s: &HScheme) -> HScheme {
    fn erase(t: &HTy) -> HTy {
        match t {
            HTy::Gen(i) => HTy::Gen(*i),
            HTy::RowGen(_) | HTy::Row(..) => HTy::Row(vec![], vec![], None),
            HTy::Fun(a, _, r) => HTy::Fun(
                Box::new(erase(a)),
                Box::new(HTy::Row(vec![], vec![], None)),
                Box::new(erase(r)),
            ),
            HTy::Con(r, args) => HTy::Con(r.clone(), args.iter().map(erase).collect()),
        }
    }
    HScheme {
        first_order: s.first_order.clone(),
        sendable: s.sendable.clone(),
        rows: 0,
        task_rows: vec![],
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
                task_rows: vec![],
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
    fn effects_are_reported_apart_from_members() {
        let g = Hash([9; 32]);
        let (e1, e2, d) = (Hash([1; 32]), Hash([2; 32]), Hash([3; 32]));
        let row = HTy::Row(
            vec![],
            vec![HLabel {
                effect: e1,
                args: vec![con(TyRef::Data { group: d, index: 0 })],
            }],
            None,
        );
        let def = HDef {
            scheme: HScheme {
                first_order: vec![],
                sendable: vec![],
                rows: 0,
                task_rows: vec![],
                ty: HTy::Fun(Box::new(HTy::Gen(0)), Box::new(row), Box::new(HTy::Gen(0))),
            },
            tyvars: vec![],
            effects: vec![],
            body: HCore::Handle {
                effect: e2,
                inst: vec![],
                body: Box::new(HCore::Op {
                    effect: e2,
                    index: 0,
                    inst: vec![],
                }),
                clauses: vec![],
                ret: None,
            },
        };
        assert_eq!(
            term_refs(&def, g).into_iter().collect::<Vec<_>>(),
            vec![MemberRef { hash: d, idx: 0 }]
        );
        assert_eq!(
            term_effect_refs(&def, g).into_iter().collect::<Vec<_>>(),
            vec![e1, e2]
        );
    }

    #[test]
    fn normalization_merges_equal_labels_anywhere_in_a_row() {
        let (a, b) = (Hash([1; 32]), Hash([2; 32]));
        let l = |e, i| HLabel {
            effect: e,
            args: vec![HTy::Gen(i)],
        };
        // `b` becomes `a`: [A(x), A(y), A(x)] merges to [A(x), A(y)].
        let map: HashMap<MemberRef, MemberRef> =
            [(MemberRef { hash: b, idx: 0 }, MemberRef { hash: a, idx: 0 })]
                .into_iter()
                .collect();
        let row = HTy::Row(vec![], vec![l(a, 0), l(b, 1), l(b, 0)], None);
        assert_eq!(
            normalize_ty(&row, Hash([0; 32]), &map),
            HTy::Row(vec![], vec![l(a, 0), l(a, 1)], None)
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
