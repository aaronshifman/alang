//! alang-types' checked forms → the hashed IR: names to references, locals to de Bruijn indices.

use std::collections::HashMap;

use alang_syntax::{last_segment, namespace_of};
use alang_types::{BUILTIN_TYPES, CPat, CheckedDef, Core, DataInfo, LocalId, Ty};

use crate::batch::{HashError, Resolve};
use crate::hash::Hash;
use crate::hir::*;

type R<T> = Result<T, HashError>;

// V7: replaced in Task 7
const EFFECTS_NOT_STORED: &str = "effects are not stored yet (V7 Task 7)";
// V7: replaced in Task 7
const ROW_PARAMS_NOT_STORED: &str = "data types with row parameters are not stored yet (V7 Task 7)";

/// `name` without the namespace `ns` it is in (unchanged when `ns` is the root or doesn't
/// prefix it: an old dotted constructor under a root type).
fn relative(ns: &str, name: &str) -> String {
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
        if let Some(m) = crate::prelude::prelude_member(name) {
            return Ok(TyRef::Data {
                group: m.hash,
                index: m.idx,
            });
        }
        let (group, index) = self
            .data
            .get(name)
            .copied()
            .or_else(|| self.external.data(name))
            .ok_or_else(|| HashError::Unresolved {
                kind: "type",
                name: name.to_string(),
            })?;
        Ok(TyRef::Data { group, index })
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
            // V7: replaced in Task 7 (user labels get their own encoding, H11).
            Ty::Row(_, user, _) if !user.is_empty() => return Err(HashError::Unfinalized),
            Ty::Row(l, _, tail) => HTy::Row(
                l.names().into_iter().map(str::to_string).collect(),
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

    fn tys(&self, ts: &[Ty]) -> R<Vec<HTy>> {
        ts.iter().map(|t| self.ty(t)).collect()
    }

    /// A data type's hashed form. Constructor names are relative to the type's namespace and an
    /// empty type is tagged with its last segment, so where a type lives doesn't change its hash.
    pub fn data(&self, d: &DataInfo) -> R<HData> {
        // V7: replaced in Task 7 (`HData.row_params` becomes a mask, H10).
        if d.row_params.contains(&true) {
            return Err(HashError::NotYet(ROW_PARAMS_NOT_STORED));
        }
        let ns = namespace_of(&d.name);
        let ctors = d
            .ctors
            .iter()
            .map(|c| {
                Ok(HCtor {
                    name: relative(ns, &c.name),
                    vars: c.scheme.vars.len() as u32,
                    row_vars: 0,
                    fields: self.tys(&c.fields)?,
                    result: self.tys(&c.result)?,
                })
            })
            .collect::<R<Vec<_>>>()?;
        Ok(HData {
            params: d.params.len() as u32,
            row_params: 0,
            tag: d
                .ctors
                .is_empty()
                .then(|| last_segment(&d.name).to_string()),
            ctors,
        })
    }

    pub fn def(&self, d: &CheckedDef) -> R<HDef> {
        Ok(HDef {
            scheme: HScheme {
                first_order: d.scheme.vars.iter().map(|v| v.first_order).collect(),
                sendable: d.scheme.vars.iter().map(|v| v.sendable).collect(),
                rows: d.scheme.rows,
                ty: self.ty(&d.scheme.ty)?,
            },
            tyvars: d.tyvars.iter().map(|v| v.first_order).collect(),
            effects: d.effects.names().into_iter().map(str::to_string).collect(),
            body: self.core(&d.body, &mut Vec::new())?,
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
            // V7: replaced in Task 7 (`HCore::Op`); effects can't be stored until then.
            Core::Op { .. } => return Err(HashError::NotYet(EFFECTS_NOT_STORED)),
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
                let tparams = tparams
                    .iter()
                    .map(|t| match t {
                        Ty::Gen(i) => Ok(*i),
                        _ => Err(HashError::Unfinalized),
                    })
                    .collect::<R<Vec<_>>>()?;
                HCore::Let {
                    tparams,
                    value: bx(v),
                    body: bx(b?),
                }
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
            // V7: replaced in Task 7 (`HCore::Handle`); effects can't be stored until then.
            Core::Handle { .. } => return Err(HashError::NotYet(EFFECTS_NOT_STORED)),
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

/// 0 is the innermost binder.
fn de_bruijn(stack: &[LocalId], id: LocalId) -> u32 {
    let pos = stack
        .iter()
        .rposition(|x| *x == id)
        .expect("Core locals are bound");
    (stack.len() - 1 - pos) as u32
}
