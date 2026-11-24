//! Unification with an occurs check, level adjustment, and the first-order constraint.

use std::rc::Rc;

use crate::effects::Labels;
use crate::ty::{TvId, Tvs, Ty};

/// What unification needs to know about type constructors.
pub trait ConInfo {
    /// Whether `name` applied to first-order arguments is first-order.
    fn con_first_order(&self, name: &str) -> bool;
    /// Whether data type `name` applied to sendable arguments is sendable: no constructor field
    /// mentions Ref or Array. Unification checks `Ref` and `Array` themselves by name.
    fn con_sendable(&self, _name: &str) -> bool {
        true
    }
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
    /// A sendable type was required (spec §4.2). `origin` names the binding that required it,
    /// `ty` is the offending type (zonked), and `culprit` is the constructor that makes it
    /// unsendable.
    NotSendable {
        origin: String,
        ty: Ty,
        culprit: String,
    },
    /// A local type equation would make a skolem contain itself (zonked type).
    SkolemOccurs(Ty),
    /// A variable from outside a GADT match arm would be bound while the arm's type equations are
    /// in force (or by the refinement itself).
    NeedsAnnotation,
    /// A skolem (an existential type) would escape the match arm that introduced it.
    Escape(Ty),
    /// The innermost pair of effect rows that could not be made equal (zonked).
    EffectMismatch(Ty, Ty),
}

impl Tvs {
    /// Makes `a` and `b` equal. On failure the failing bind changes nothing, but earlier sibling
    /// sub-terms of the same call may already have been unified; that is not rolled back.
    pub fn unify(&mut self, info: &dyn ConInfo, a: &Ty, b: &Ty) -> Result<(), UnifyError> {
        let a = self.head(a);
        let b = self.head(b);
        if self.is_row(&a) || self.is_row(&b) {
            return self.unify_rows(&a, &b);
        }
        match (&*a, &*b) {
            (Ty::Gen(_) | Ty::RowGen(_), _) | (_, Ty::Gen(_) | Ty::RowGen(_)) => {
                panic!("Gen reached unification; instantiate with subst_gen first")
            }
            (Ty::Var(x), Ty::Var(y)) if x == y => Ok(()),
            (Ty::Var(x), Ty::Var(y)) => {
                // Bind the deeper variable, so that outer variables stay unbound when possible.
                if self.level(*x) >= self.level(*y) {
                    self.bind(info, *x, &b)
                } else {
                    self.bind(info, *y, &a)
                }
            }
            (Ty::Var(x), _) => self.bind(info, *x, &b),
            (_, Ty::Var(y)) => self.bind(info, *y, &a),
            (Ty::Skolem(i, _), Ty::Skolem(j, _)) if i == j => Ok(()),
            // Bind the deeper skolem, so that a pattern's skolems point at annotation skolems
            // (and first-order requirements on the latter reach them through `bind_skolem`).
            (Ty::Skolem(i, _), Ty::Skolem(j, _))
                if self.refining && self.skolem_level(*i) < self.skolem_level(*j) =>
            {
                self.bind_skolem(info, *j, &a)
            }
            (Ty::Skolem(i, _), _) if self.refining => self.bind_skolem(info, *i, &b),
            (_, Ty::Skolem(j, _)) if self.refining => self.bind_skolem(info, *j, &a),
            (Ty::Con(n, xs), Ty::Con(m, ys)) if n == m && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.unify(info, x, y)?;
                }
                Ok(())
            }
            (Ty::Fun(a1, e1, r1), Ty::Fun(a2, e2, r2)) => {
                self.unify(info, a1, a2)?;
                self.unify(info, e1, e2)?;
                self.unify(info, r1, r2)
            }
            _ => Err(UnifyError::Mismatch(self.zonk(&a), self.zonk(&b))),
        }
    }

    /// Unifies two rows by rewriting (after Leijen 2014): labels are a set, and each side may end
    /// in a row variable. Row variables are bound without the GADT floor or escape checks: a row
    /// holds no type, so a local type equation can't leak through one.
    fn unify_rows(&mut self, a: &Ty, b: &Ty) -> Result<(), UnifyError> {
        // Unreachable by kinding: a row only ever meets a row (an arrow's row position, or a
        // row variable's binding). Reported as a plain mismatch rather than a panic.
        if !(self.is_row(a) && self.is_row(b)) {
            return Err(UnifyError::Mismatch(self.zonk(a), self.zonk(b)));
        }
        let (la, ta) = self.row_parts(a);
        let (lb, tb) = self.row_parts(b);
        if matches!(ta, Some(Ty::RowGen(_))) || matches!(tb, Some(Ty::RowGen(_))) {
            panic!("RowGen reached unification; instantiate with subst_scheme first")
        }
        let only_a = la.minus(lb);
        let only_b = lb.minus(la);
        let ta_is_tb = ta.is_some() && ta == tb;
        let ok = match (ta, tb) {
            (None, None) => la == lb,
            (Some(t), None) => self.close_tail(&t, la, lb),
            (None, Some(t)) => self.close_tail(&t, lb, la),
            // One tail: `[la | x] = [lb | x]`. Labels form a set (no duplicates, unlike Koka's
            // scoped labels), so this holds exactly when `x` has the labels only one side
            // names: `x := [la Δ lb | x']` is the most general solution. A rigid tail can't
            // take them. This is what lets a recursive call sit under an effect-adding
            // higher-order function, e.g. `(spawn s (fn () (f n)))` inside `f`, where `f`'s
            // row must equal `[exn async | f's row]`.
            (Some(x), Some(_)) if ta_is_tb => {
                la == lb
                    || match self.row_var(&x) {
                        Some(v) => {
                            let r = self.fresh_row(self.level(v));
                            self.bind_row(v, Ty::open_row(only_a.union(only_b), r));
                            true
                        }
                        None => false,
                    }
            }
            (Some(x), Some(y)) => match (self.row_var(&x), self.row_var(&y)) {
                (Some(vx), Some(vy)) if only_a.is_empty() && only_b.is_empty() => {
                    if self.level(vx) >= self.level(vy) {
                        self.bind_row(vx, y)
                    } else {
                        self.bind_row(vy, x)
                    }
                    true
                }
                (Some(vx), Some(vy)) => {
                    let r = self.fresh_row(self.level(vx).min(self.level(vy)));
                    self.bind_row(vx, Ty::open_row(only_b, r.clone()));
                    self.bind_row(vy, Ty::open_row(only_a, r));
                    true
                }
                // A rigid tail (a skolem) can take no labels: what the other side lacks must
                // come from the variable.
                (Some(vx), None) if only_a.is_empty() => {
                    self.bind_row(vx, Ty::open_row(only_b, y));
                    true
                }
                (None, Some(vy)) if only_b.is_empty() => {
                    self.bind_row(vy, Ty::open_row(only_a, x));
                    true
                }
                _ => false,
            },
        };
        if ok {
            Ok(())
        } else {
            Err(UnifyError::EffectMismatch(self.zonk(a), self.zonk(b)))
        }
    }

    /// `[have | t] = [want]` (closed): `t` must be a row variable, and `have` a subset of `want`.
    fn close_tail(&mut self, t: &Ty, have: Labels, want: Labels) -> bool {
        match self.row_var(t) {
            Some(v) if want.contains(have) => {
                self.bind_row(v, Ty::closed_row(want.minus(have)));
                true
            }
            _ => false,
        }
    }

    fn row_var(&self, t: &Ty) -> Option<TvId> {
        match t {
            Ty::Var(v) if self.vars[v.0 as usize].row => Some(*v),
            _ => None,
        }
    }

    /// The two tails are distinct and each is fresh or rigid, so no binding can create a cycle:
    /// no occurs check is needed.
    fn bind_row(&mut self, v: TvId, row: Ty) {
        let level = self.vars[v.0 as usize].level;
        self.lower_levels(&row, level);
        self.vars[v.0 as usize].binding = Some(Rc::new(row));
    }

    fn bind(&mut self, info: &dyn ConInfo, v: TvId, t: &Ty) -> Result<(), UnifyError> {
        if self.occurs(v, t) {
            return Err(UnifyError::Occurs(v, self.zonk(t)));
        }
        let level = self.vars[v.0 as usize].level;
        if self.floor.is_some_and(|f| level < f) {
            return Err(UnifyError::NeedsAnnotation);
        }
        if let Some(s) = self.escaping_skolem(t, level) {
            return Err(UnifyError::Escape(s));
        }
        if self.vars[v.0 as usize].first_order
            && let Some(bad) = self.first_order_violation(info, t)
        {
            return Err(UnifyError::NotFirstOrder(bad));
        }
        if let Some(origin) = self.vars[v.0 as usize].sendable.clone()
            && let Some(culprit) = self.sendable_violation(info, t)
        {
            return Err(UnifyError::NotSendable {
                origin,
                ty: self.zonk(t),
                culprit,
            });
        }
        self.lower_levels(t, level);
        if self.vars[v.0 as usize].first_order {
            self.flag_first_order(t);
        }
        if let Some(origin) = self.vars[v.0 as usize].sendable.clone() {
            self.flag_sendable(t, &origin);
        }
        // Under local equations, store the equation-applied type: the binding outlives the
        // equations (which `restore_local` undoes), and checks deferred past the arm must still
        // see what the type was while they held.
        let t = if self.eq_log.is_empty() {
            t.clone()
        } else {
            self.zonk(t)
        };
        self.vars[v.0 as usize].binding = Some(Rc::new(t));
        Ok(())
    }

    fn bind_skolem(&mut self, info: &dyn ConInfo, id: u32, t: &Ty) -> Result<(), UnifyError> {
        if self.skolem_occurs(id, t) {
            return Err(UnifyError::SkolemOccurs(self.zonk(t)));
        }
        // Unlike first-order below, sendable only checks and never forces: sound under R2, since
        // the runtime checks every boundary whatever the static type.
        if let Some(origin) = self.skolems[id as usize].sendable.clone()
            && let Some(culprit) = self.sendable_violation(info, t)
        {
            return Err(UnifyError::NotSendable {
                origin,
                ty: self.zonk(t),
                culprit,
            });
        }
        // A first-order skolem stands for a type its callers must make first-order, so in force
        // of the equation that is a fact about `t`: skolems in it (even a pattern's) are
        // first-order too. Only functions and non-first-order constructors contradict it.
        if self.skolems[id as usize].first_order {
            if let Some(bad) = self.structural_violation(info, t) {
                return Err(UnifyError::NotFirstOrder(bad));
            }
            self.force_first_order(t);
        }
        self.skolems[id as usize].binding = Some(Rc::new(t.clone()));
        self.eq_log.push(id);
        Ok(())
    }

    /// The first type constructor in `t` that makes it unsendable: `Ref`, `Array`, or a data
    /// type whose fields hold one. Variables, skolems and function types are fine: a function's
    /// captures are checked when it crosses a task boundary (spec §4.3).
    pub fn sendable_violation(&self, info: &dyn ConInfo, t: &Ty) -> Option<String> {
        match &*self.head(t) {
            Ty::Var(_) | Ty::Skolem(..) | Ty::Row(..) | Ty::RowGen(_) => None,
            Ty::Fun(a, _, r) => self
                .sendable_violation(info, a)
                .or_else(|| self.sendable_violation(info, r)),
            Ty::Con(n, xs) => {
                if n == "Ref" || n == "Array" || !info.con_sendable(n) {
                    return Some(n.clone());
                }
                xs.iter().find_map(|x| self.sendable_violation(info, x))
            }
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Flags every unbound variable and flaggable skolem in `t` as sendable, required by
    /// `origin`. Only call after `sendable_violation` passed.
    fn flag_sendable(&mut self, t: &Ty, origin: &str) {
        match &*self.head(t) {
            Ty::Var(w) => {
                let slot = &mut self.vars[w.0 as usize];
                if slot.sendable.is_none() {
                    slot.sendable = Some(origin.to_string());
                }
            }
            Ty::Skolem(id, _) => {
                let slot = &mut self.skolems[*id as usize];
                if slot.flaggable && slot.sendable.is_none() {
                    slot.sendable = Some(origin.to_string());
                }
            }
            Ty::Con(_, xs) => xs.iter().for_each(|x| self.flag_sendable(x, origin)),
            Ty::Row(..) | Ty::RowGen(_) => {}
            Ty::Fun(a, _, r) => {
                self.flag_sendable(a, origin);
                self.flag_sendable(r, origin);
            }
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Requires `t` to be sendable, for `origin`. All or nothing, like `require_first_order`.
    pub fn require_sendable(
        &mut self,
        info: &dyn ConInfo,
        t: &Ty,
        origin: &str,
    ) -> Result<(), UnifyError> {
        if let Some(culprit) = self.sendable_violation(info, t) {
            return Err(UnifyError::NotSendable {
                origin: origin.to_string(),
                ty: self.zonk(t),
                culprit,
            });
        }
        self.flag_sendable(t, origin);
        Ok(())
    }

    fn skolem_occurs(&self, id: u32, t: &Ty) -> bool {
        match &*self.head(t) {
            Ty::Skolem(j, _) => *j == id,
            Ty::Con(_, xs) => xs.iter().any(|x| self.skolem_occurs(id, x)),
            Ty::Fun(a, _, r) => self.skolem_occurs(id, a) || self.skolem_occurs(id, r),
            Ty::Var(_) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => false,
        }
    }

    /// A skolem in `t` introduced deeper than `level`, if any.
    fn escaping_skolem(&self, t: &Ty, level: u32) -> Option<Ty> {
        match &*self.head(t) {
            Ty::Skolem(id, n) => {
                (self.skolems[*id as usize].level > level).then(|| Ty::Skolem(*id, n.clone()))
            }
            Ty::Con(_, xs) => xs.iter().find_map(|x| self.escaping_skolem(x, level)),
            Ty::Fun(a, _, r) => self
                .escaping_skolem(a, level)
                .or_else(|| self.escaping_skolem(r, level)),
            Ty::Var(_) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => None,
        }
    }

    /// Unifies a GADT constructor's result type with the scrutinee type. Unbound skolems may be
    /// bound (local equations, undone by `restore_local`), and variables of a level below `floor`
    /// may not be bound. If an equation was added, the floor stays in force until `restore_local`;
    /// otherwise it is lifted again.
    pub fn unify_refining(
        &mut self,
        info: &dyn ConInfo,
        a: &Ty,
        b: &Ty,
        floor: u32,
    ) -> Result<(), UnifyError> {
        let before = self.eq_log.len();
        let prev = self.floor;
        self.refining = true;
        self.floor = Some(prev.map_or(floor, |p| p.max(floor)));
        let r = self.unify(info, a, b);
        self.refining = false;
        // Keep the floor only if an equation constrains a skolem from outside this pattern (an
        // annotation skolem, or one from an enclosing arm: level below `floor`). Equations on
        // the pattern's own fresh skolems (e.g. `a := Int` from a concrete scrutinee) say
        // nothing about outer types, so outer variables may still be bound. That is sound
        // because, while those equations are in force, `bind` stores zonked types (so an outer
        // variable never captures the skolem itself) and the escape check resolves through
        // equations (so an unbound own skolem still cannot escape).
        let outer_equation = self.eq_log[before..]
            .iter()
            .any(|id| self.skolems[*id as usize].level < floor);
        if !outer_equation {
            self.floor = prev;
        }
        r
    }

    fn occurs(&self, v: TvId, t: &Ty) -> bool {
        match &*self.head(t) {
            Ty::Var(w) => *w == v,
            Ty::Con(_, xs) => xs.iter().any(|x| self.occurs(v, x)),
            Ty::Fun(a, e, r) => self.occurs(v, a) || self.occurs(v, e) || self.occurs(v, r),
            Ty::Row(_, Some(tail)) => self.occurs(v, tail),
            Ty::Skolem(..) | Ty::Row(_, None) | Ty::RowGen(_) => false,
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Variables in `t` may not stay deeper than `level` once `t` is reachable from it.
    pub(crate) fn lower_levels(&mut self, t: &Ty, level: u32) {
        match &*self.head(t) {
            Ty::Var(w) => {
                let slot = &mut self.vars[w.0 as usize];
                if slot.level > level {
                    slot.level = level;
                }
            }
            Ty::Con(_, xs) => {
                for x in xs {
                    self.lower_levels(x, level);
                }
            }
            Ty::Fun(a, e, r) => {
                self.lower_levels(a, level);
                self.lower_levels(e, level);
                self.lower_levels(r, level);
            }
            Ty::Row(_, Some(tail)) => self.lower_levels(tail, level),
            Ty::Skolem(..) | Ty::Row(_, None) | Ty::RowGen(_) => {}
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// The first subterm of `t` (zonked) that cannot be first-order, if any. Pure: unbound
    /// variables and annotation skolems are fine, since they can still become first-order. An
    /// unbound skolem introduced by a pattern cannot, so it is a violation.
    pub fn first_order_violation(&self, info: &dyn ConInfo, t: &Ty) -> Option<Ty> {
        match &*self.head(t) {
            Ty::Var(_) | Ty::Row(..) | Ty::RowGen(_) => None,
            Ty::Skolem(id, n) => {
                let slot = &self.skolems[*id as usize];
                (!slot.flaggable && !slot.first_order).then(|| Ty::Skolem(*id, n.clone()))
            }
            Ty::Fun(..) => Some(self.zonk(t)),
            Ty::Con(n, xs) => {
                if !info.con_first_order(n) {
                    return Some(self.zonk(t));
                }
                xs.iter().find_map(|x| self.first_order_violation(info, x))
            }
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Like `first_order_violation`, but every skolem is fine: only functions and constructors
    /// that are not first-order are violations.
    fn structural_violation(&self, info: &dyn ConInfo, t: &Ty) -> Option<Ty> {
        match &*self.head(t) {
            Ty::Var(_) | Ty::Skolem(..) | Ty::Row(..) | Ty::RowGen(_) => None,
            Ty::Fun(..) => Some(self.zonk(t)),
            Ty::Con(n, xs) => {
                if !info.con_first_order(n) {
                    return Some(self.zonk(t));
                }
                xs.iter().find_map(|x| self.structural_violation(info, x))
            }
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Flags every unbound variable and skolem in `t`, including pattern skolems: `t` is known to
    /// be first-order. Only call after `structural_violation` passed.
    fn force_first_order(&mut self, t: &Ty) {
        match &*self.head(t) {
            Ty::Var(w) => self.vars[w.0 as usize].first_order = true,
            Ty::Skolem(id, _) => {
                let slot = &mut self.skolems[*id as usize];
                if !slot.first_order {
                    slot.first_order = true;
                    // An annotation skolem's flag is a requirement on callers and may stay; a
                    // pattern skolem's is a fact that holds only under the current equations.
                    if !slot.flaggable {
                        self.forced_log.push(*id);
                    }
                }
            }
            Ty::Con(_, xs) => xs.iter().for_each(|x| self.force_first_order(x)),
            Ty::Row(..) | Ty::RowGen(_) => {}
            Ty::Fun(a, _, r) => {
                self.force_first_order(a);
                self.force_first_order(r);
            }
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Flags every unbound variable and (flaggable) skolem in `t`. Only call after the check
    /// passed.
    fn flag_first_order(&mut self, t: &Ty) {
        match &*self.head(t) {
            Ty::Var(w) => self.vars[w.0 as usize].first_order = true,
            Ty::Skolem(id, _) => {
                let slot = &mut self.skolems[*id as usize];
                if slot.flaggable {
                    slot.first_order = true;
                }
            }
            Ty::Con(_, xs) => xs.iter().for_each(|x| self.flag_first_order(x)),
            Ty::Row(..) | Ty::RowGen(_) => {}
            Ty::Fun(a, _, r) => {
                self.flag_first_order(a);
                self.flag_first_order(r);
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
