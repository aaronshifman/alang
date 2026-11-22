//! Unification with an occurs check, level adjustment, and the first-order constraint.

use crate::ty::{TvId, Tvs, Ty};

/// What unification needs to know about type constructors.
pub trait ConInfo {
    /// Whether `name` applied to first-order arguments is first-order.
    fn con_first_order(&self, name: &str) -> bool;
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnifyError {
    /// The innermost pair of types that could not be made equal (zonked).
    Mismatch(Ty, Ty),
    /// Binding the variable to this type would create an infinite type.
    Occurs(TvId, Ty),
    /// A first-order type was required, but this type contains a function (zonked).
    NotFirstOrder(Ty),
}

impl Tvs {
    pub fn unify(&mut self, info: &dyn ConInfo, a: &Ty, b: &Ty) -> Result<(), UnifyError> {
        let a = self.resolve(a);
        let b = self.resolve(b);
        match (&a, &b) {
            (Ty::Gen(_), _) | (_, Ty::Gen(_)) => {
                panic!("Gen reached unification; instantiate with subst_gen first")
            }
            (Ty::Var(x), Ty::Var(y)) if x == y => Ok(()),
            (Ty::Var(x), _) => self.bind(info, *x, &b),
            (_, Ty::Var(y)) => self.bind(info, *y, &a),
            (Ty::Skolem(i, _), Ty::Skolem(j, _)) if i == j => Ok(()),
            (Ty::Con(n, xs), Ty::Con(m, ys)) if n == m && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.unify(info, x, y)?;
                }
                Ok(())
            }
            (Ty::Fun(a1, r1), Ty::Fun(a2, r2)) => {
                self.unify(info, a1, a2)?;
                self.unify(info, r1, r2)
            }
            _ => Err(UnifyError::Mismatch(self.zonk(&a), self.zonk(&b))),
        }
    }

    fn bind(&mut self, info: &dyn ConInfo, v: TvId, t: &Ty) -> Result<(), UnifyError> {
        if self.occurs(v, t) {
            return Err(UnifyError::Occurs(v, self.zonk(t)));
        }
        let level = self.vars[v.0 as usize].level;
        self.lower_levels(t, level);
        if self.vars[v.0 as usize].first_order {
            self.require_first_order(info, t)?;
        }
        self.vars[v.0 as usize].binding = Some(t.clone());
        Ok(())
    }

    fn occurs(&self, v: TvId, t: &Ty) -> bool {
        match self.resolve(t) {
            Ty::Var(w) => w == v,
            Ty::Con(_, xs) => xs.iter().any(|x| self.occurs(v, x)),
            Ty::Fun(a, r) => self.occurs(v, &a) || self.occurs(v, &r),
            Ty::Skolem(..) => false,
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Variables in `t` may not stay deeper than `level` once `t` is reachable from it.
    fn lower_levels(&mut self, t: &Ty, level: u32) {
        match self.resolve(t) {
            Ty::Var(w) => {
                let slot = &mut self.vars[w.0 as usize];
                if slot.level > level {
                    slot.level = level;
                }
            }
            Ty::Con(_, xs) => {
                for x in &xs {
                    self.lower_levels(x, level);
                }
            }
            Ty::Fun(a, r) => {
                self.lower_levels(&a, level);
                self.lower_levels(&r, level);
            }
            Ty::Skolem(..) => {}
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Requires `t` to be first-order. Unbound variables and skolems are flagged, so the
    /// requirement carries over to whatever they become (or into the generalized scheme).
    pub fn require_first_order(&mut self, info: &dyn ConInfo, t: &Ty) -> Result<(), UnifyError> {
        match self.resolve(t) {
            Ty::Var(w) => {
                self.vars[w.0 as usize].first_order = true;
                Ok(())
            }
            Ty::Skolem(id, _) => {
                self.skolems[id as usize].first_order = true;
                Ok(())
            }
            Ty::Fun(..) => Err(UnifyError::NotFirstOrder(self.zonk(t))),
            Ty::Con(n, xs) => {
                if !info.con_first_order(&n) {
                    return Err(UnifyError::NotFirstOrder(self.zonk(t)));
                }
                for x in &xs {
                    self.require_first_order(info, x)?;
                }
                Ok(())
            }
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }
}
