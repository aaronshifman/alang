//! alang-types' checked forms → the hashed IR: names to references, locals to de Bruijn indices.

use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap};

use alang_syntax::{last_segment, namespace_of};
use alang_types::{
    BUILTIN_TYPES, CPat, CheckedDef, Core, DataInfo, LocalId, RecBinding, Ty, ULabel,
};

use crate::batch::{HashError, Resolve};
use crate::hash::Hash;
use crate::hir::*;

type R<T> = Result<T, HashError>;

/// `name` without the namespace `ns` it is in (unchanged when `ns` is the root or doesn't
/// prefix it: an old dotted constructor under a root type).
pub(crate) fn relative(ns: &str, name: &str) -> String {
    if ns.is_empty() {
        return name.to_string();
    }
    match name.strip_prefix(ns).and_then(|r| r.strip_prefix('.')) {
        Some(r) => r.to_string(),
        None => name.to_string(),
    }
}

pub(crate) struct Ctx<'a> {
    /// Names of the data group being hashed, in input order (empty when hashing terms).
    pub data_local: &'a [String],
    /// Names of the term group being hashed, in input order.
    pub term_local: &'a [String],
    /// Data types and definitions hashed earlier in this batch.
    pub data: &'a HashMap<String, (Hash, u32)>,
    pub terms: &'a HashMap<String, (Hash, u32)>,
    /// Effects hashed earlier in this batch.
    pub effects: &'a HashMap<String, Hash>,
    /// Every effect name resolved so far, with its hash (H25: `hash_batch` checks they are
    /// distinct by hash).
    pub mentioned: &'a RefCell<BTreeMap<String, Hash>>,
    pub external: &'a dyn Resolve,
}

impl Ctx<'_> {
    fn ty_ref(&self, name: &str) -> R<TyRef> {
        if BUILTIN_TYPES.iter().any(|(n, _)| *n == name) {
            return Ok(TyRef::Builtin(name.to_string()));
        }
        if let Some(i) = self.data_local.iter().position(|n| n == name) {
            return Ok(TyRef::Local(i as u32));
        }
        // `data` before the prelude: the prelude builder resolves a later group's mentions of
        // an earlier group's types through it, before `prelude()` exists. A user batch's
        // `data` never holds a prelude name (they can't be defined).
        if let Some(&(group, index)) = self.data.get(name) {
            return Ok(TyRef::Data { group, index });
        }
        if let Some(m) = crate::prelude::prelude_member(name) {
            return Ok(TyRef::Data {
                group: m.hash,
                index: m.idx,
            });
        }
        let (group, index) = self
            .external
            .data(name)
            .ok_or_else(|| HashError::Unresolved {
                kind: "type",
                name: name.to_string(),
            })?;
        Ok(TyRef::Data { group, index })
    }

    /// An effect is its own group, always hashed before its users (H11): never `Local`.
    fn effect_ref(&self, name: &str) -> R<Hash> {
        let h = self
            .effects
            .get(name)
            .copied()
            .or_else(|| self.external.effect(name))
            .ok_or_else(|| HashError::Unresolved {
                kind: "effect",
                name: name.to_string(),
            })?;
        self.mentioned.borrow_mut().insert(name.to_string(), h);
        Ok(h)
    }

    /// User labels, sorted by effect hash (H11). Two names of one effect in one row are
    /// refused (H25; `hash_batch` refuses them first).
    fn labels(&self, user: &[ULabel]) -> R<Vec<HLabel>> {
        let mut out = user
            .iter()
            .map(|l| {
                let label = HLabel {
                    effect: self.effect_ref(&l.name)?,
                    args: self.tys(&l.args)?,
                };
                Ok((label, &l.name))
            })
            .collect::<R<Vec<_>>>()?;
        out.sort_by_key(|(l, _)| l.effect);
        if let Some(w) = out.windows(2).find(|w| w[0].0.effect == w[1].0.effect) {
            let mut names = [w[0].1.clone(), w[1].1.clone()];
            names.sort();
            return Err(HashError::DuplicateEffect { names });
        }
        Ok(out.into_iter().map(|(l, _)| l).collect())
    }

    fn term_ref(&self, name: &str) -> R<TermRef> {
        if let Some(i) = self.term_local.iter().position(|n| n == name) {
            return Ok(TermRef::Local(i as u32));
        }
        let (group, index) = self
            .terms
            .get(name)
            .copied()
            .or_else(|| self.external.term(name))
            .ok_or_else(|| HashError::Unresolved {
                kind: "definition",
                name: name.to_string(),
            })?;
        Ok(TermRef::Def { group, index })
    }

    pub fn ty(&self, t: &Ty) -> R<HTy> {
        Ok(match t {
            Ty::Gen(i) => HTy::Gen(*i),
            Ty::Con(n, args) => HTy::Con(self.ty_ref(n)?, self.tys(args)?),
            Ty::Fun(a, e, r) => HTy::Fun(
                Box::new(self.ty(a)?),
                Box::new(self.ty(e)?),
                Box::new(self.ty(r)?),
            ),
            Ty::Row(l, user, tail) => HTy::Row(
                l.names().into_iter().map(str::to_string).collect(),
                self.labels(user)?,
                tail.as_deref()
                    .map(|t| self.ty(t).map(Box::new))
                    .transpose()?,
            ),
            Ty::RowGen(j) => HTy::RowGen(*j),
            Ty::Var(_) | Ty::Skolem(..) => {
                return Err(HashError::Unfinalized);
            }
        })
    }

    pub fn tys(&self, ts: &[Ty]) -> R<Vec<HTy>> {
        ts.iter().map(|t| self.ty(t)).collect()
    }

    /// A data type's hashed form. Constructor names are relative to the type's namespace and an
    /// empty type is tagged with its last segment, so where a type lives doesn't change its hash.
    pub fn data(&self, d: &DataInfo) -> R<HData> {
        // Bit i set: parameter i is a row (H10). The checker allows a row parameter only below
        // position 32.
        let mut mask = 0u32;
        for (i, row) in d.row_params.iter().enumerate() {
            if *row {
                let bit = u32::try_from(i)
                    .ok()
                    .and_then(|i| 1u32.checked_shl(i))
                    .ok_or_else(|| {
                        HashError::Inconsistent(format!("row parameter {i} of {}", d.name))
                    })?;
                mask |= bit;
            }
        }
        let row_vars = d.row_params.iter().filter(|r| **r).count() as u32;
        let ns = namespace_of(&d.name);
        let ctors = d
            .ctors
            .iter()
            .map(|c| {
                Ok(HCtor {
                    name: relative(ns, &c.name),
                    vars: c.scheme.vars.len() as u32,
                    row_vars,
                    fields: self.tys(&c.fields)?,
                    result: self.tys(&c.result)?,
                })
            })
            .collect::<R<Vec<_>>>()?;
        Ok(HData {
            params: d.params.len() as u32,
            row_params: mask,
            tag: d
                .ctors
                .is_empty()
                .then(|| last_segment(&d.name).to_string()),
            ctors,
            options: HOptions {
                opaque: d.opaque,
                generate_via: d.generate_via.as_deref().map(|f| relative(ns, f)),
                canonical_via: d.canonical_via.as_deref().map(|g| relative(ns, g)),
            },
        })
    }

    pub fn def(&self, d: &CheckedDef) -> R<HDef> {
        Ok(HDef {
            scheme: HScheme {
                first_order: d.scheme.vars.iter().map(|v| v.first_order).collect(),
                sendable: d.scheme.vars.iter().map(|v| v.sendable).collect(),
                rows: d.scheme.rows,
                task_rows: d.scheme.task_rows.clone(),
                ty: self.ty(&d.scheme.ty)?,
            },
            tyvars: d.tyvars.iter().map(|v| v.first_order).collect(),
            effects: d.effects.names().into_iter().map(str::to_string).collect(),
            body: self.core(&d.body, &mut Vec::new())?,
        })
    }

    /// A `letrec`'s members and body, with the members already on `stack`.
    fn letrec(&self, binds: &[RecBinding], body: &Core, stack: &mut Vec<LocalId>) -> R<HCore> {
        let mut out = Vec::with_capacity(binds.len());
        for b in binds {
            out.push(HRecBind {
                tparams: gen_indices(&b.tparams)?,
                ty: self.ty(&b.ty)?,
                value: self.core(&b.value, stack)?,
            });
        }
        Ok(HCore::LetRec {
            binds: out,
            body: Box::new(self.core(body, stack)?),
        })
    }

    fn core(&self, c: &Core, stack: &mut Vec<LocalId>) -> R<HCore> {
        let bx = |c: HCore| Box::new(c);
        Ok(match c {
            Core::Lit(l) => HCore::Lit(l.clone()),
            Core::Local { id, inst } => HCore::Var {
                index: de_bruijn(stack, *id),
                inst: self.tys(inst)?,
            },
            Core::Global { name, inst } => HCore::Ref {
                target: self.term_ref(name)?,
                inst: self.tys(inst)?,
            },
            Core::Builtin { name, inst } => HCore::Builtin {
                name: name.clone(),
                inst: self.tys(inst)?,
            },
            Core::Op {
                effect,
                index,
                inst,
            } => HCore::Op {
                effect: self.effect_ref(effect)?,
                index: *index as u32,
                inst: self.tys(inst)?,
            },
            Core::Ctor {
                type_name,
                index,
                inst,
                args,
                ..
            } => HCore::Ctor {
                ty: self.ty_ref(type_name)?,
                index: *index as u32,
                inst: self.tys(inst)?,
                args: args
                    .iter()
                    .map(|a| self.core(a, stack))
                    .collect::<R<Vec<_>>>()?,
            },
            Core::App(f, a) => HCore::App(bx(self.core(f, stack)?), bx(self.core(a, stack)?)),
            Core::Lam {
                param,
                param_ty,
                body,
            } => {
                stack.push(*param);
                let b = self.core(body, stack);
                stack.pop();
                HCore::Lam {
                    param_ty: self.ty(param_ty)?,
                    body: bx(b?),
                }
            }
            Core::Let {
                id,
                tparams,
                value,
                body,
            } => {
                let v = self.core(value, stack)?;
                stack.push(*id);
                let b = self.core(body, stack);
                stack.pop();
                HCore::Let {
                    tparams: gen_indices(tparams)?,
                    value: bx(v),
                    body: bx(b?),
                }
            }
            Core::LetRec { binds, body } => {
                // The members are binders in order: member `j` of `n` is index `n - 1 - j` in
                // every value and in the body.
                stack.extend(binds.iter().map(|b| b.id));
                let r = self.letrec(binds, body, stack);
                stack.truncate(stack.len() - binds.len());
                r?
            }
            Core::If(a, b, c) => HCore::If(
                bx(self.core(a, stack)?),
                bx(self.core(b, stack)?),
                bx(self.core(c, stack)?),
            ),
            Core::Match {
                scrut,
                scrut_ty,
                arms,
            } => {
                let s = self.core(scrut, stack)?;
                let mut out = Vec::new();
                for arm in arms {
                    let mark = stack.len();
                    let p = self.pat(&arm.pat, stack);
                    let b = p.and_then(|p| Ok((p, self.core(&arm.body, stack)?)));
                    stack.truncate(mark);
                    out.push(b?);
                }
                HCore::Match {
                    scrut: bx(s),
                    scrut_ty: self.ty(scrut_ty)?,
                    arms: out,
                }
            }
            Core::Quote(e) => HCore::Quote(bx(self.core(e, stack)?)),
            Core::Splice(e) => HCore::Splice(bx(self.core(e, stack)?)),
            // TH1, temporary: holes are stored from Task 4.
            Core::Hole { .. } => {
                return Err(HashError::Inconsistent(
                    "holes are stored from TH1 task 4".to_string(),
                ));
            }
            // Clauses and the return clause are lambda chains: they bind like `Core::Lam` (H6).
            Core::Handle {
                effect,
                inst,
                body,
                clauses,
                ret,
            } => HCore::Handle {
                effect: self.effect_ref(effect)?,
                inst: self.tys(inst)?,
                body: bx(self.core(body, stack)?),
                clauses: clauses
                    .iter()
                    .map(|c| self.core(c, stack))
                    .collect::<R<Vec<_>>>()?,
                ret: ret
                    .as_deref()
                    .map(|r| self.core(r, stack).map(Box::new))
                    .transpose()?,
            },
        })
    }

    /// Converts a pattern, pushing its binders left to right.
    fn pat(&self, p: &CPat, stack: &mut Vec<LocalId>) -> R<HPat> {
        Ok(match p {
            CPat::Wild => HPat::Wild,
            CPat::Bind(id) => {
                stack.push(*id);
                HPat::Bind
            }
            CPat::Lit(l) => HPat::Lit(l.clone()),
            CPat::Ctor {
                type_name,
                index,
                fields,
                ..
            } => HPat::Ctor {
                ty: self.ty_ref(type_name)?,
                index: *index as u32,
                fields: fields
                    .iter()
                    .map(|f| self.pat(f, stack))
                    .collect::<R<Vec<_>>>()?,
            },
        })
    }
}

/// A generalized local's own type parameters, which finalizing made `Gen`s.
fn gen_indices(tparams: &[Ty]) -> R<Vec<u32>> {
    tparams
        .iter()
        .map(|t| match t {
            Ty::Gen(i) => Ok(*i),
            _ => Err(HashError::Unfinalized),
        })
        .collect()
}

/// 0 is the innermost binder.
fn de_bruijn(stack: &[LocalId], id: LocalId) -> u32 {
    let pos = stack
        .iter()
        .rposition(|x| *x == id)
        .expect("Core locals are bound");
    (stack.len() - 1 - pos) as u32
}
