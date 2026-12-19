//! After checking: zonk Core and map quantified variables and skolems to `Gen` indices. Core
//! types are erased of rows; a definition's scheme keeps them (`scheme_ty`).

use std::collections::HashMap;

use crate::core::{Core, CoreArm, RecBinding};
use crate::infer::{TvRef, tv_ref};
use crate::ty::{Scheme, SchemeVar, Tvs, Ty, letter_name, map_labels};

pub(crate) struct Finalizer<'a> {
    tvs: &'a Tvs,
    local_schemes: &'a [Scheme],
    map: HashMap<TvRef, u32>,
    /// The definition's quantified row variables (or row skolems), as `RowGen` indices.
    rows: HashMap<TvRef, u32>,
    tyvars: Vec<SchemeVar>,
}

impl<'a> Finalizer<'a> {
    /// `top`: the definition's own type parameters (unbound variables or skolems) with their
    /// scheme variables, in scheme order. They become `Gen(0..)`. `top_rows`: its quantified row
    /// variables (or row skolems), in scheme order. They become `RowGen(0..)` in `scheme_ty`.
    pub fn new(
        tvs: &'a Tvs,
        local_schemes: &'a [Scheme],
        top: &[(Ty, SchemeVar)],
        top_rows: &[Ty],
    ) -> Self {
        let mut map = HashMap::new();
        let mut tyvars = Vec::new();
        for (i, (t, v)) in top.iter().enumerate() {
            map.insert(tv_ref(t), i as u32);
            tyvars.push(v.clone());
        }
        let rows = top_rows
            .iter()
            .enumerate()
            .map(|(i, t)| (tv_ref(t), i as u32))
            .collect();
        Finalizer {
            tvs,
            local_schemes,
            map,
            rows,
            tyvars,
        }
    }

    /// Zonks `t` and maps type parameters to `Gen`. Any other unbound variable is unconstrained, so
    /// it becomes `Unit`. Rows are erased (every arrow is pure): Core types are informational.
    pub fn ty(&self, t: &Ty) -> Ty {
        map_ty(&self.tvs.zonk(t), &self.map, None)
    }

    /// `ty` for a definition's scheme: rows are kept, the quantified row variables become
    /// `RowGen`, and any other free row variable is closed (dropped from its row).
    pub fn scheme_ty(&self, t: &Ty) -> Ty {
        map_ty(&self.tvs.zonk(t), &self.map, Some(&self.rows))
    }

    fn tys(&self, ts: Vec<Ty>) -> Vec<Ty> {
        ts.iter().map(|t| self.ty(t)).collect()
    }

    /// Finalizes a definition body. Returns it with the definition-wide type parameters: the
    /// `top` ones first, then those of generalized `let`s and `letrec` members in traversal order:
    /// for a `letrec`, every member's first (a variable they share once), then the `let`s inside
    /// its values.
    pub fn finish(mut self, core: Core) -> (Core, Vec<SchemeVar>) {
        let core = self.core(core);
        (core, self.tyvars)
    }

    /// `finish`, also mapping `extra` (a type inside the body) as `scheme_ty` does, once the
    /// body's generalized `let`s and `letrec` members have their `Gen` indices.
    pub fn finish_with(mut self, core: Core, extra: &Ty) -> (Core, Vec<SchemeVar>, Ty) {
        let core = self.core(core);
        let extra = self.scheme_ty(extra);
        (core, self.tyvars, extra)
    }

    /// Registers a generalized local's own type parameters as definition type parameters, in
    /// order, and returns them as `Gen`s. `shared` is true for a `letrec` member only.
    fn own_tparams(&mut self, id: u32, tparams: &[Ty], shared: bool) -> Vec<Ty> {
        let schemes = self.local_schemes;
        let scheme = &schemes[id as usize];
        let mut params = Vec::new();
        for (i, t) in tparams.iter().enumerate() {
            // `letrec` members are monomorphic in each other's values, so they generalize shared
            // variables: one index each, which every member's type and value then agree on. A
            // plain `let` never gets here: its variables are fresh to its value.
            if let Some(&idx) = self.map.get(&tv_ref(t)) {
                debug_assert!(shared, "a let's type parameter is already mapped");
                params.push(Ty::Gen(idx));
                continue;
            }
            let idx = self.tyvars.len() as u32;
            self.tyvars.push(SchemeVar {
                name: letter_name(idx as usize),
                first_order: scheme.vars[i].first_order,
                sendable: scheme.vars[i].sendable,
            });
            self.map.insert(tv_ref(t), idx);
            params.push(Ty::Gen(idx));
        }
        params
    }

    fn core(&mut self, c: Core) -> Core {
        match c {
            Core::Lit(l) => Core::Lit(l),
            Core::Hole { name, index } => Core::Hole { name, index },
            Core::Local { id, inst } => Core::Local {
                id,
                inst: self.tys(inst),
            },
            Core::Global { name, inst } => Core::Global {
                name,
                inst: self.tys(inst),
            },
            Core::Builtin { name, inst } => Core::Builtin {
                name,
                inst: self.tys(inst),
            },
            Core::Op {
                effect,
                index,
                inst,
            } => Core::Op {
                effect,
                index,
                inst: self.tys(inst),
            },
            Core::Ctor {
                name,
                type_name,
                index,
                inst,
                args,
            } => Core::Ctor {
                name,
                type_name,
                index,
                inst: self.tys(inst),
                args: args.into_iter().map(|a| self.core(a)).collect(),
            },
            Core::App(f, a) => Core::App(Box::new(self.core(*f)), Box::new(self.core(*a))),
            Core::Lam {
                param,
                param_ty,
                body,
            } => Core::Lam {
                param,
                param_ty: self.ty(&param_ty),
                body: Box::new(self.core(*body)),
            },
            Core::Let {
                id,
                tparams,
                value,
                body,
            } => {
                let params = self.own_tparams(id, &tparams, false);
                Core::Let {
                    id,
                    tparams: params,
                    value: Box::new(self.core(*value)),
                    body: Box::new(self.core(*body)),
                }
            }
            Core::LetRec { binds, body } => {
                // Every member's tparams first: a member's value may mention another's.
                let params: Vec<Vec<Ty>> = binds
                    .iter()
                    .map(|b| self.own_tparams(b.id, &b.tparams, true))
                    .collect();
                let binds = binds
                    .into_iter()
                    .zip(params)
                    .map(|(b, tparams)| RecBinding {
                        id: b.id,
                        tparams,
                        ty: self.ty(&b.ty),
                        value: self.core(b.value),
                    })
                    .collect();
                Core::LetRec {
                    binds,
                    body: Box::new(self.core(*body)),
                }
            }
            Core::Quote(e) => Core::Quote(Box::new(self.core(*e))),
            Core::Splice(e) => Core::Splice(Box::new(self.core(*e))),
            Core::Handle {
                effect,
                inst,
                body,
                clauses,
                ret,
            } => Core::Handle {
                effect,
                inst: self.tys(inst),
                body: Box::new(self.core(*body)),
                clauses: clauses.into_iter().map(|c| self.core(c)).collect(),
                ret: ret.map(|r| Box::new(self.core(*r))),
            },
            Core::If(a, b, c) => Core::If(
                Box::new(self.core(*a)),
                Box::new(self.core(*b)),
                Box::new(self.core(*c)),
            ),
            Core::Match {
                scrut,
                scrut_ty,
                arms,
            } => Core::Match {
                scrut: Box::new(self.core(*scrut)),
                scrut_ty: self.ty(&scrut_ty),
                arms: arms
                    .into_iter()
                    .map(|a| CoreArm {
                        pat: a.pat,
                        body: self.core(a.body),
                    })
                    .collect(),
            },
        }
    }
}

/// `rows`: `None` erases rows; otherwise the row variables to map to `RowGen`.
fn map_ty(t: &Ty, map: &HashMap<TvRef, u32>, rows: Option<&HashMap<TvRef, u32>>) -> Ty {
    match t {
        Ty::Var(v) => match map.get(&TvRef::Var(*v)) {
            Some(i) => Ty::Gen(*i),
            // `alang_lower::Elem::of` relies on this default (an array of it is `Elem::Imm`).
            None => Ty::unit(),
        },
        Ty::Skolem(id, n) => match map.get(&TvRef::Skolem(*id)) {
            Some(i) => Ty::Gen(*i),
            None => Ty::Skolem(*id, n.clone()),
        },
        Ty::Con(n, xs) => Ty::Con(n.clone(), xs.iter().map(|x| map_ty(x, map, rows)).collect()),
        Ty::Fun(a, e, r) => {
            let e = match rows {
                None => Ty::pure_row(),
                Some(_) => map_ty(e, map, rows),
            };
            Ty::arrow(map_ty(a, map, rows), e, map_ty(r, map, rows))
        }
        // A data type's row argument (an arrow's row is handled above): erased with the rest
        // (H16).
        Ty::Row(..) if rows.is_none() => Ty::pure_row(),
        Ty::Row(l, u, None) => Ty::Row(*l, map_labels(u, |x| map_ty(x, map, rows)), None),
        Ty::Row(l, u, Some(tail)) => {
            let u = map_labels(u, |x| map_ty(x, map, rows));
            let tail = match (tail.as_ref(), rows) {
                (Ty::Var(v), Some(rows)) => rows.get(&TvRef::Var(*v)).copied(),
                (Ty::Skolem(id, _), Some(rows)) => rows.get(&TvRef::Skolem(*id)).copied(),
                _ => None,
            };
            match tail {
                Some(j) => Ty::open_row_with(*l, u, Ty::RowGen(j)),
                None => Ty::Row(*l, u, None),
            }
        }
        Ty::Gen(i) => Ty::Gen(*i),
        Ty::RowGen(j) => Ty::RowGen(*j),
    }
}
