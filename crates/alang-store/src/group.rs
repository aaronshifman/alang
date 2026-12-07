//! Canonical member order, renumbering of in-group references, and group hashing.

use crate::encode::{encode_data_group, encode_data_shape, encode_term_group, encode_term_shape};
use crate::hash::Hash;
use crate::hir::*;

/// A hashed group: its members in canonical order, their encoding, and its hash.
#[derive(Debug, Clone, PartialEq)]
pub struct HashedGroup<T> {
    pub hash: Hash,
    pub members: Vec<T>,
    pub bytes: Vec<u8>,
}

/// The canonical order: by shape hash, ties broken by input position. Returns, for each input
/// position, its canonical index.
fn canonical_indices(shapes: &[Hash]) -> Vec<u32> {
    let mut order: Vec<usize> = (0..shapes.len()).collect();
    order.sort_by_key(|&i| (shapes[i], i));
    let mut idx = vec![0u32; shapes.len()];
    for (canon, &orig) in order.iter().enumerate() {
        idx[orig] = canon as u32;
    }
    idx
}

fn reorder<T>(members: Vec<T>, idx: &[u32]) -> Vec<T> {
    let mut slots: Vec<Option<T>> = (0..members.len()).map(|_| None).collect();
    for (orig, m) in members.into_iter().enumerate() {
        slots[idx[orig] as usize] = Some(m);
    }
    slots
        .into_iter()
        .map(|m| m.expect("idx is a permutation"))
        .collect()
}

/// `members[i]` refers to `members[j]` as `TyRef::Local(j)`. Returns the hashed group and each
/// input member's canonical index.
pub fn hash_data_group(mut members: Vec<HData>) -> (HashedGroup<HData>, Vec<u32>) {
    let shapes: Vec<Hash> = members
        .iter()
        .map(|m| Hash::of(&encode_data_shape(m)))
        .collect();
    let idx = canonical_indices(&shapes);
    for m in &mut members {
        for c in &mut m.ctors {
            c.fields
                .iter_mut()
                .chain(c.result.iter_mut())
                .for_each(|t| renumber_ty(t, &idx));
        }
    }
    let members = reorder(members, &idx);
    let bytes = encode_data_group(&members);
    (
        HashedGroup {
            hash: Hash::of(&bytes),
            members,
            bytes,
        },
        idx,
    )
}

/// `members[i]` refers to `members[j]` as `TermRef::Local(j)`. Returns the hashed group and
/// each input member's canonical index.
pub fn hash_term_group(mut members: Vec<HDef>) -> (HashedGroup<HDef>, Vec<u32>) {
    let shapes: Vec<Hash> = members
        .iter()
        .map(|m| Hash::of(&encode_term_shape(m)))
        .collect();
    let idx = canonical_indices(&shapes);
    for m in &mut members {
        renumber_core(&mut m.body, &idx);
    }
    let members = reorder(members, &idx);
    let bytes = encode_term_group(&members);
    (
        HashedGroup {
            hash: Hash::of(&bytes),
            members,
            bytes,
        },
        idx,
    )
}

fn renumber_ty(t: &mut HTy, idx: &[u32]) {
    match t {
        HTy::Gen(_) | HTy::RowGen(_) => {}
        HTy::Con(r, args) => {
            if let TyRef::Local(i) = r {
                *i = idx[*i as usize];
            }
            args.iter_mut().for_each(|a| renumber_ty(a, idx));
        }
        HTy::Fun(a, e, r) => {
            renumber_ty(a, idx);
            renumber_ty(e, idx);
            renumber_ty(r, idx);
        }
        // Effect hashes are never `Local` (an effect is its own group); label arguments may
        // refer to the group.
        HTy::Row(_, user, tail) => {
            user.iter_mut()
                .flat_map(|l| l.args.iter_mut())
                .for_each(|a| renumber_ty(a, idx));
            if let Some(t) = tail {
                renumber_ty(t, idx);
            }
        }
    }
}

/// Term groups contain no in-group *type* references (data types are hashed first), so only
/// `TermRef::Local` is renumbered.
fn renumber_core(c: &mut HCore, idx: &[u32]) {
    debug_assert!(
        no_local_tys(c),
        "term groups must not contain TyRef::Local (data types are hashed before terms)"
    );
    match c {
        HCore::Ref {
            target: TermRef::Local(i),
            ..
        } => *i = idx[*i as usize],
        HCore::Lit(_)
        | HCore::Var { .. }
        | HCore::Ref { .. }
        | HCore::Builtin { .. }
        | HCore::Op { .. }
        | HCore::Hole { .. } => {}
        HCore::Ctor { args, .. } => args.iter_mut().for_each(|a| renumber_core(a, idx)),
        HCore::App(a, b) => {
            renumber_core(a, idx);
            renumber_core(b, idx);
        }
        HCore::Lam { body, .. } | HCore::Quote(body) | HCore::Splice(body) => {
            renumber_core(body, idx)
        }
        HCore::Let { value, body, .. } => {
            renumber_core(value, idx);
            renumber_core(body, idx);
        }
        HCore::LetRec { binds, body } => {
            binds
                .iter_mut()
                .for_each(|b| renumber_core(&mut b.value, idx));
            renumber_core(body, idx);
        }
        HCore::If(a, b, c) => {
            renumber_core(a, idx);
            renumber_core(b, idx);
            renumber_core(c, idx);
        }
        HCore::Match { scrut, arms, .. } => {
            renumber_core(scrut, idx);
            arms.iter_mut().for_each(|(_, b)| renumber_core(b, idx));
        }
        HCore::Handle {
            body, clauses, ret, ..
        } => {
            renumber_core(body, idx);
            clauses.iter_mut().for_each(|c| renumber_core(c, idx));
            if let Some(r) = ret {
                renumber_core(r, idx);
            }
        }
    }
}

fn ty_has_local(t: &HTy) -> bool {
    match t {
        HTy::Gen(_) | HTy::RowGen(_) => false,
        HTy::Con(r, args) => matches!(r, TyRef::Local(_)) || args.iter().any(ty_has_local),
        HTy::Fun(a, e, r) => ty_has_local(a) || ty_has_local(e) || ty_has_local(r),
        HTy::Row(_, user, tail) => {
            user.iter().flat_map(|l| &l.args).any(ty_has_local)
                || tail.as_deref().is_some_and(ty_has_local)
        }
    }
}

fn pat_has_local(p: &HPat) -> bool {
    match p {
        HPat::Wild | HPat::Bind | HPat::Lit(_) => false,
        HPat::Ctor { ty, fields, .. } => {
            matches!(ty, TyRef::Local(_)) || fields.iter().any(pat_has_local)
        }
    }
}

/// Checks only this node's own types and patterns; `renumber_core` visits every node.
fn no_local_tys(c: &HCore) -> bool {
    let tys_ok = |ts: &[HTy]| !ts.iter().any(ty_has_local);
    match c {
        HCore::Lit(_)
        | HCore::If(..)
        | HCore::App(..)
        | HCore::Quote(_)
        | HCore::Splice(_)
        | HCore::Hole { .. } => true,
        HCore::Var { inst, .. }
        | HCore::Ref { inst, .. }
        | HCore::Builtin { inst, .. }
        | HCore::Op { inst, .. }
        | HCore::Handle { inst, .. } => tys_ok(inst),
        HCore::Ctor { ty, inst, .. } => !matches!(ty, TyRef::Local(_)) && tys_ok(inst),
        HCore::Lam { param_ty, .. } => !ty_has_local(param_ty),
        HCore::Let { .. } => true,
        HCore::LetRec { binds, .. } => !binds.iter().any(|b| ty_has_local(&b.ty)),
        HCore::Match { scrut_ty, arms, .. } => {
            !ty_has_local(scrut_ty) && !arms.iter().any(|(p, _)| pat_has_local(p))
        }
    }
}
