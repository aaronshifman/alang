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
    /// A first-order type was required, but this subterm (zonked) is not first-order: either a
    /// function type or a constructor that is not first-order.
    NotFirstOrder(Ty),
}

impl Tvs {
    /// Makes `a` and `b` equal. On failure the failing bind changes nothing, but earlier sibling
    /// sub-terms of the same call may already have been unified; that is not rolled back.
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
        if self.vars[v.0 as usize].first_order
            && let Some(bad) = self.first_order_violation(info, t)
        {
            return Err(UnifyError::NotFirstOrder(bad));
        }
        let level = self.vars[v.0 as usize].level;
        self.lower_levels(t, level);
        if self.vars[v.0 as usize].first_order {
            self.flag_first_order(t);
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
    pub(crate) fn lower_levels(&mut self, t: &Ty, level: u32) {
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

    /// The first subterm of `t` (zonked) that cannot be first-order, if any. Pure: unbound
    /// variables and skolems are fine, since they can still become first-order.
    pub fn first_order_violation(&self, info: &dyn ConInfo, t: &Ty) -> Option<Ty> {
        match self.resolve(t) {
            Ty::Var(_) | Ty::Skolem(..) => None,
            Ty::Fun(..) => Some(self.zonk(t)),
            Ty::Con(n, xs) => {
                if !info.con_first_order(&n) {
                    return Some(self.zonk(t));
                }
                xs.iter().find_map(|x| self.first_order_violation(info, x))
            }
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Flags every unbound variable and skolem in `t`. Only call after the check passed.
    fn flag_first_order(&mut self, t: &Ty) {
        match self.resolve(t) {
            Ty::Var(w) => self.vars[w.0 as usize].first_order = true,
            Ty::Skolem(id, _) => self.skolems[id as usize].first_order = true,
            Ty::Con(_, xs) => xs.iter().for_each(|x| self.flag_first_order(x)),
            Ty::Fun(a, r) => {
                self.flag_first_order(&a);
                self.flag_first_order(&r);
            }
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Requires `t` to be first-order. Unbound variables and skolems are flagged, so the
    /// requirement carries over to whatever they become (or into the generalized scheme).
    /// All or nothing: on error nothing is flagged.
    pub fn require_first_order(&mut self, info: &dyn ConInfo, t: &Ty) -> Result<(), UnifyError> {
        if let Some(bad) = self.first_order_violation(info, t) {
            return Err(UnifyError::NotFirstOrder(bad));
        }
        self.flag_first_order(t);
        Ok(())
    }
}
