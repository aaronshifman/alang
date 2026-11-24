//! After checking: zonk Core and map quantified variables and skolems to `Gen` indices.

use std::collections::HashMap;

use crate::core::{Core, CoreArm};
use crate::infer::{TvRef, tv_ref};
use crate::ty::{Scheme, SchemeVar, Tvs, Ty, letter_name};

pub(crate) struct Finalizer<'a> {
    tvs: &'a Tvs,
    local_schemes: &'a [Scheme],
    map: HashMap<TvRef, u32>,
    tyvars: Vec<SchemeVar>,
}

impl<'a> Finalizer<'a> {
    /// `top`: the definition's own type parameters (unbound variables or skolems) with their
    /// scheme variables, in scheme order. They become `Gen(0..)`.
    pub fn new(tvs: &'a Tvs, local_schemes: &'a [Scheme], top: &[(Ty, SchemeVar)]) -> Self {
        let mut map = HashMap::new();
        let mut tyvars = Vec::new();
        for (i, (t, v)) in top.iter().enumerate() {
            map.insert(tv_ref(t), i as u32);
            tyvars.push(v.clone());
        }
        Finalizer {
            tvs,
            local_schemes,
            map,
            tyvars,
        }
    }

    /// Zonks `t` and maps type parameters to `Gen`. Any other unbound variable is unconstrained, so
    /// it becomes `Unit`.
    pub fn ty(&self, t: &Ty) -> Ty {
        map_ty(&self.tvs.zonk(t), &self.map)
    }

    fn tys(&self, ts: Vec<Ty>) -> Vec<Ty> {
        ts.iter().map(|t| self.ty(t)).collect()
    }

    /// Finalizes a definition body. Returns it with the definition-wide type parameters: the
    /// `top` ones first, then those of generalized `let`s in traversal order.
    pub fn finish(mut self, core: Core) -> (Core, Vec<SchemeVar>) {
        let core = self.core(core);
        (core, self.tyvars)
    }

    fn core(&mut self, c: Core) -> Core {
        match c {
            Core::Lit(l) => Core::Lit(l),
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
                let schemes = self.local_schemes;
                let scheme = &schemes[id as usize];
                let mut params = Vec::new();
                for (i, t) in tparams.iter().enumerate() {
                    let idx = self.tyvars.len() as u32;
                    self.tyvars.push(SchemeVar {
                        name: letter_name(idx as usize),
                        first_order: scheme.vars[i].first_order,
                        sendable: scheme.vars[i].sendable,
                    });
                    self.map.insert(tv_ref(t), idx);
                    params.push(Ty::Gen(idx));
                }
                Core::Let {
                    id,
                    tparams: params,
                    value: Box::new(self.core(*value)),
                    body: Box::new(self.core(*body)),
                }
            }
            Core::Quote(e) => Core::Quote(Box::new(self.core(*e))),
            Core::Splice(e) => Core::Splice(Box::new(self.core(*e))),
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

fn map_ty(t: &Ty, map: &HashMap<TvRef, u32>) -> Ty {
    match t {
        Ty::Var(v) => match map.get(&TvRef::Var(*v)) {
            Some(i) => Ty::Gen(*i),
            None => Ty::unit(),
        },
        Ty::Skolem(id, n) => match map.get(&TvRef::Skolem(*id)) {
            Some(i) => Ty::Gen(*i),
            None => Ty::Skolem(*id, n.clone()),
        },
        Ty::Con(n, xs) => Ty::Con(n.clone(), xs.iter().map(|x| map_ty(x, map)).collect()),
        Ty::Fun(a, r) => Ty::fun(map_ty(a, map), map_ty(r, map)),
        Ty::Gen(i) => Ty::Gen(*i),
    }
}
