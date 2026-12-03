//! Unification with an occurs check, level adjustment, and the first-order constraint.

use std::rc::Rc;

use crate::effects::{Labels, RowLabels};
use alang_syntax::AstPath;

use crate::ty::{Link, TaskFlag, TvId, Tvs, Ty, ULabel};

/// What unification needs to know about type constructors.
pub trait ConInfo {
    /// Whether eq, compare, hash and show can walk `name` applied to structural arguments (a
    /// canonical-via type can, even if it holds a function). Not "holds no function": that is
    /// `DataInfo::first_order`.
    fn con_structural(&self, name: &str) -> bool;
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
    /// The innermost pair of effect rows that could not be made equal (zonked). With `true`, they
    /// were met inside a type constructor's argument (Ref, Array, Chan, a data type), where no
    /// row is ever opened: the rows must be equal, and fewer effects do not fit either.
    EffectMismatch(Ty, Ty, bool),
    /// A task row (H9) would hold the user label `label`: the thunk of `origin` runs on another
    /// task, where no handler is installed. With `rigid`, `label` names a rigid row variable
    /// (that can't be required to hold no user label) instead.
    UserEffectInTask {
        origin: String,
        label: String,
        rigid: bool,
    },
}

impl UnifyError {
    /// Marks an effect mismatch as met inside a type constructor's argument.
    fn in_constructor(self) -> Self {
        match self {
            UnifyError::EffectMismatch(x, y, _) => UnifyError::EffectMismatch(x, y, true),
            e => e,
        }
    }
}

impl Tvs {
    /// Makes `a` and `b` equal. On failure the failing bind changes nothing, but earlier sibling
    /// sub-terms of the same call may already have been unified; that is not rolled back.
    pub fn unify(&mut self, info: &dyn ConInfo, a: &Ty, b: &Ty) -> Result<(), UnifyError> {
        let a = self.head(a);
        let b = self.head(b);
        if self.is_row(&a) || self.is_row(&b) {
            return self.unify_rows(info, &a, &b);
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
                    self.unify(info, x, y).map_err(UnifyError::in_constructor)?;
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
    /// in a row variable. A builtin-only row holds no type, so binding a row variable to one
    /// skips the occurs, escape and GADT floor checks. A user label's arguments are types: they
    /// are unified with the full checks (H2), and `bind_row` applies `bind`'s checks to a row
    /// that carries user labels.
    fn unify_rows(&mut self, info: &dyn ConInfo, a: &Ty, b: &Ty) -> Result<(), UnifyError> {
        let r = self.unify_rows_now(info, a, b);
        if r.is_err() {
            // A failed unification is reported; what it queued is not required any more.
            self.pending_links.clear();
        }
        r
    }

    fn unify_rows_now(&mut self, info: &dyn ConInfo, a: &Ty, b: &Ty) -> Result<(), UnifyError> {
        // Unreachable by kinding: a row only ever meets a row (an arrow's row position, or a
        // row variable's binding). Reported as a plain mismatch rather than a panic.
        if !(self.is_row(a) && self.is_row(b)) {
            return Err(UnifyError::Mismatch(self.zonk(a), self.zonk(b)));
        }
        let (mut la, mut ua, mut ta) = self.row_parts(a);
        let (mut lb, mut ub, mut tb) = self.row_parts(b);
        if matches!(ta, Some(Ty::RowGen(_))) || matches!(tb, Some(Ty::RowGen(_))) {
            panic!("RowGen reached unification; instantiate with subst_scheme first")
        }
        // One label per name (U3): a name met twice along one side's chain, or on both sides,
        // has its arguments unified. That can bind a tail read above (a label argument may
        // mention a row's own tail, inside an arrow), so read both rows again until neither
        // tail is bound. With no user labels (the common case) none of this runs.
        if !(ua.is_empty() && ub.is_empty()) {
            loop {
                ua = self.merge_duplicates(info, ua)?;
                ub = self.merge_duplicates(info, ub)?;
                self.unify_common(info, &ua, &ub)?;
                if !self.tail_bound(&ta) && !self.tail_bound(&tb) {
                    break;
                }
                (la, ua, ta) = self.row_parts(a);
                (lb, ub, tb) = self.row_parts(b);
            }
        }
        let (la, lb) = (RowLabels::new(la, ua), RowLabels::new(lb, ub));
        let only_a = la.minus(&lb);
        let only_b = lb.minus(&la);
        let same = only_a.is_empty() && only_b.is_empty();
        let ta_is_tb = ta.is_some() && ta == tb;
        let ok = match (ta, tb) {
            (None, None) => same,
            (Some(t), None) => self.close_tail(&t, &la, &lb)?,
            (None, Some(t)) => self.close_tail(&t, &lb, &la)?,
            // One tail: `[la | x] = [lb | x]`. Labels form a set (no duplicates, unlike Koka's
            // scoped labels), so this holds exactly when `x` has the labels only one side
            // names: `x := [la Δ lb | x']` is the most general solution. A rigid tail can't
            // take them. This is what lets a recursive call sit under an effect-adding
            // higher-order function, e.g. `(spawn (fn () (f n)) s)` inside `f`, where `f`'s
            // row must equal `[exn async | f's row]`.
            (Some(x), Some(_)) if ta_is_tb => {
                same || match self.row_var(&x) {
                    Some(v) => {
                        let r = self.fresh_row(self.level(v));
                        self.bind_row(v, only_a.union(&only_b).into_row(Some(r)))?;
                        true
                    }
                    None => false,
                }
            }
            (Some(x), Some(y)) => match (self.row_var(&x), self.row_var(&y)) {
                (Some(vx), Some(vy)) if same => {
                    if self.level(vx) >= self.level(vy) {
                        self.bind_row(vx, y)?
                    } else {
                        self.bind_row(vy, x)?
                    }
                    true
                }
                // Bound one after the other, so the second check sees the first binding.
                (Some(vx), Some(vy)) => {
                    let r = self.fresh_row(self.level(vx).min(self.level(vy)));
                    if (self.is_pinned(vx) || self.is_pinned(vy))
                        && let Ty::Var(t) = r
                    {
                        self.pin(t);
                    }
                    self.bind_row(vx, only_b.into_row(Some(r.clone())))?;
                    self.bind_row(vy, only_a.into_row(Some(r)))?;
                    true
                }
                // A rigid tail (a skolem) can take no labels: what the other side lacks must
                // come from the variable.
                (Some(vx), None) if only_a.is_empty() => {
                    self.bind_row(vx, only_b.into_row(Some(y)))?;
                    true
                }
                (None, Some(vy)) if only_b.is_empty() => {
                    self.bind_row(vy, only_a.into_row(Some(x)))?;
                    true
                }
                _ => false,
            },
        };
        if !ok {
            return Err(UnifyError::EffectMismatch(
                self.zonk(a),
                self.zonk(b),
                false,
            ));
        }
        self.flush_links(info)
    }

    /// Requires the inclusions queued by `bind_row` (H23): each bound task row's labels are
    /// included in its links' rows. Run once a unification's bindings are all made, as an
    /// inclusion may bind variables the unification was about to bind.
    pub(crate) fn flush_links(&mut self, info: &dyn ConInfo) -> Result<(), UnifyError> {
        while let Some((labels, rigid, target)) = self.pending_links.pop() {
            self.include_row(info, labels, rigid, &target)?;
        }
        Ok(())
    }

    /// Requires `[labels | rigid]` (closed, or open in the skolem `rigid`) to be included in
    /// `target`, binding `target`'s flexible tail as `add_labels` does.
    fn include_row(
        &mut self,
        info: &dyn ConInfo,
        labels: Labels,
        rigid: Option<Ty>,
        target: &Ty,
    ) -> Result<(), UnifyError> {
        let (have, user, tail) = self.row_parts(target);
        let wanted = match rigid {
            None if have.contains(labels) => return Ok(()),
            None => {
                let level = match &tail {
                    Some(Ty::Var(v)) => self.level(*v),
                    _ => 0,
                };
                Ty::open_row(labels, self.fresh_row(level))
            }
            Some(sk) if have.contains(labels) && tail.as_ref() == Some(&sk) => return Ok(()),
            // The target must end in the same rigid row: as restrictive as sharing it.
            Some(sk) => Ty::open_row_with(have.union(labels), user, sk),
        };
        self.unify(info, target, &wanted)
    }

    /// Whether a tail read by `row_parts` has been bound since (by a variable binding or a local
    /// equation).
    fn tail_bound(&self, t: &Option<Ty>) -> bool {
        match t {
            Some(Ty::Var(v)) => self.vars[v.0 as usize].binding.is_some(),
            Some(Ty::Skolem(id, _)) => self.skolems[*id as usize].binding.is_some(),
            _ => false,
        }
    }

    /// One label per name: sorts `user` by name and, for a name that occurs twice (two flattened
    /// row nodes), unifies the arguments and keeps the first.
    pub(crate) fn merge_duplicates(
        &mut self,
        info: &dyn ConInfo,
        mut user: Vec<ULabel>,
    ) -> Result<Vec<ULabel>, UnifyError> {
        if user.len() < 2 || user.is_sorted_by(|a, b| a.name < b.name) {
            return Ok(user);
        }
        user.sort_by(|a, b| a.name.cmp(&b.name));
        let mut out: Vec<ULabel> = Vec::with_capacity(user.len());
        for u in user {
            match out.last() {
                Some(prev) if prev.name == u.name => self.unify_args(info, prev, &u)?,
                _ => out.push(u),
            }
        }
        Ok(out)
    }

    /// One label per name in every row nested in `t` (arguments, results, data arguments and
    /// label arguments), not only the top one: same-named labels' arguments are unified (H2).
    /// Run before a type is zonked for good (generalization), so that `zonk` keeping the first
    /// of two same-named labels loses nothing. Repeats until nothing more is bound, as a merge
    /// can make another row's labels equal.
    pub(crate) fn merge_nested(&mut self, info: &dyn ConInfo, t: &Ty) -> Result<(), UnifyError> {
        loop {
            let before = self.zonk(t);
            self.merge_pass(info, t)?;
            if self.zonk(t) == before {
                return Ok(());
            }
        }
    }

    fn merge_pass(&mut self, info: &dyn ConInfo, t: &Ty) -> Result<(), UnifyError> {
        let head = self.resolve(t);
        match &head {
            Ty::Con(_, xs) => xs.iter().try_for_each(|x| self.merge_pass(info, x)),
            Ty::Fun(a, e, r) => {
                self.merge_pass(info, a)?;
                self.merge_pass(info, e)?;
                self.merge_pass(info, r)
            }
            Ty::Row(..) => {
                let (_, user, _) = self.row_parts(&head);
                for x in user.iter().flat_map(|u| &u.args) {
                    self.merge_pass(info, x)?;
                }
                self.merge_duplicates(info, user).map(|_| ())
            }
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::RowGen(_) => Ok(()),
        }
    }

    /// Unifies the arguments of each name present in both `a` and `b`.
    pub(crate) fn unify_common(
        &mut self,
        info: &dyn ConInfo,
        a: &[ULabel],
        b: &[ULabel],
    ) -> Result<(), UnifyError> {
        if a.is_empty() || b.is_empty() {
            return Ok(());
        }
        for x in a {
            if let Some(y) = b.iter().find(|y| y.name == x.name) {
                self.unify_args(info, x, y)?;
            }
        }
        Ok(())
    }

    /// Unifies the arguments of two labels of the same effect, pairwise.
    fn unify_args(&mut self, info: &dyn ConInfo, x: &ULabel, y: &ULabel) -> Result<(), UnifyError> {
        if x.args.len() != y.args.len() {
            let show = |u: &ULabel| {
                Ty::Con(
                    u.name.clone(),
                    u.args.iter().map(|t| self.zonk(t)).collect(),
                )
            };
            return Err(UnifyError::Mismatch(show(x), show(y)));
        }
        for (s, t) in x.args.iter().zip(&y.args) {
            self.unify(info, s, t)?;
        }
        Ok(())
    }

    /// `[label | row]`, flat. If `row` already holds the label's effect, the arguments are
    /// unified instead and `row` is returned (one label per name, H2).
    pub fn extend_row(
        &mut self,
        info: &dyn ConInfo,
        label: ULabel,
        row: Ty,
    ) -> Result<Ty, UnifyError> {
        let (l, user, tail) = self.row_parts(&row);
        let mut user = self.merge_duplicates(info, user)?;
        if let Some(u) = user.iter().find(|u| u.name == label.name) {
            let u = u.clone();
            self.unify_args(info, &label, &u)?;
            return Ok(row);
        }
        user.insert(0, label);
        Ok(RowLabels::new(l, user).into_row(tail))
    }

    /// `[have | t] = [want]` (closed): `t` must be a row variable, and `have` a subset of `want`.
    fn close_tail(
        &mut self,
        t: &Ty,
        have: &RowLabels,
        want: &RowLabels,
    ) -> Result<bool, UnifyError> {
        match self.row_var(t) {
            Some(v) if want.contains(have) => {
                self.bind_row(v, want.minus(have).into_row(None))?;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn row_var(&self, t: &Ty) -> Option<TvId> {
        match t {
            Ty::Var(v) if self.vars[v.0 as usize].row => Some(*v),
            _ => None,
        }
    }

    /// Binds the unbound row variable `v` to `row`. A builtin-only row holds no type, and its
    /// tail is distinct from `v` and fresh or rigid, so it needs no checks. A row with user
    /// labels holds types (their arguments), which may mention `v` (inside an arrow) or a
    /// skolem, so it gets `bind`'s occurs, floor and escape checks.
    ///
    /// A task row (H9) may only be bound to a row without user labels. Its flag and links pass
    /// to the row's tail, and the inclusions its links require are queued for `flush_links`.
    fn bind_row(&mut self, v: TvId, row: Ty) -> Result<(), UnifyError> {
        debug_assert!(
            self.vars[v.0 as usize].binding.is_none(),
            "binding a bound row variable"
        );
        if let Some(flag) = self.vars[v.0 as usize].task_row.clone() {
            let links = std::mem::take(&mut self.vars[v.0 as usize].links);
            if let Err(e) = self.require_task_row(&row, &flag, &links) {
                self.vars[v.0 as usize].links = links;
                return Err(e);
            }
        }
        let level = self.vars[v.0 as usize].level;
        let row = if matches!(&row, Ty::Row(_, u, _) if !u.is_empty()) {
            if self.occurs(v, &row) {
                return Err(UnifyError::Occurs(v, self.zonk(&row)));
            }
            if self.floor.is_some_and(|f| level < f) {
                return Err(UnifyError::NeedsAnnotation);
            }
            if let Some(s) = self.escaping_skolem(&row, level) {
                return Err(UnifyError::Escape(s));
            }
            // As in `bind`: the binding outlives the local equations in force.
            if self.eq_log.is_empty() {
                row
            } else {
                self.zonk(&row)
            }
        } else {
            row
        };
        self.lower_levels(&row, level);
        // A pinned row's labels arrive through its tail (H37).
        if self.vars[v.0 as usize].pinned
            && let Some(Ty::Var(t)) = self.row_parts(&row).2
        {
            self.pin(t);
        }
        self.vars[v.0 as usize].binding = Some(Rc::new(row));
        Ok(())
    }

    /// Requires `row` to be a task row (H9) with `flag` and the links `links` (H23): it may hold
    /// no user label (nor end in a rigid row that can't be flagged). Then its unbound tail takes
    /// the flag and the links, and the inclusion of its labels in each link's row is queued for
    /// `flush_links`. Nothing changes on failure.
    pub(crate) fn require_task_row(
        &mut self,
        row: &Ty,
        flag: &TaskFlag,
        links: &[Link],
    ) -> Result<(), UnifyError> {
        if let Some((label, rigid)) = self.task_row_violation(row) {
            return Err(UnifyError::UserEffectInTask {
                origin: flag.origin.clone(),
                label,
                rigid,
            });
        }
        let (labels, _, tail) = self.row_parts(row);
        let mut rigid = None;
        match &tail {
            Some(Ty::Var(t)) => {
                let t = *t;
                if self.vars[t.0 as usize].task_row.is_none() {
                    self.vars[t.0 as usize].task_row = Some(flag.clone());
                }
                // A link whose row ends in `t` already holds whatever `t` will.
                for l in links {
                    if self.row_parts(&l.target).2 != Some(Ty::Var(t)) {
                        self.link(t, l.target.clone(), l.at.clone());
                    }
                }
            }
            Some(Ty::Skolem(id, _)) => {
                let slot = &mut self.skolems[*id as usize];
                if slot.task_row.is_none() {
                    slot.task_row = Some(flag.clone());
                }
                rigid = tail.clone();
            }
            _ => {}
        }
        if !labels.is_empty() || rigid.is_some() {
            for l in links {
                self.pending_links
                    .push((labels, rigid.clone(), l.target.clone()));
            }
        }
        Ok(())
    }

    /// What keeps `row` from being a task row: a user label, or (`true`) the name of a rigid tail
    /// that can't be flagged.
    pub(crate) fn task_row_violation(&self, row: &Ty) -> Option<(String, bool)> {
        let (_, user, tail) = self.row_parts(row);
        match (user.first(), tail) {
            (Some(u), _) => Some((u.name.clone(), false)),
            (None, Some(Ty::Skolem(id, name))) if !self.skolems[id as usize].flaggable => {
                Some((name, true))
            }
            _ => None,
        }
    }

    /// Collapses the links that would otherwise be lost when the rows of `tys` created deeper
    /// than `level` are quantified (H24): a link with its task row among them, or with its call
    /// row among them while the task row lives on outside. Collapsing unifies the task row with
    /// the call row (V3's sharing), which may make other rows quantified or task rows, so it
    /// repeats until nothing changes. A link whose task row is neither (a thunk that reaches no
    /// type, as at a direct `spawn` of a literal thunk) is left: its labels are already included.
    /// On failure, the error, the two rows and where the link was made.
    pub(crate) fn collapse_links(
        &mut self,
        info: &dyn ConInfo,
        level: u32,
        tys: &[Ty],
    ) -> Result<(), (UnifyError, Ty, Ty, AstPath)> {
        loop {
            let vars = &self.vars;
            self.linked.retain(|v| {
                let slot = &vars[v.0 as usize];
                slot.binding.is_none() && !slot.links.is_empty()
            });
            if self.linked.is_empty() {
                return Ok(());
            }
            let mut quantified = Vec::new();
            for t in tys {
                self.free_row_vars(t, &mut quantified);
            }
            quantified.retain(|v| self.gen_level(*v) > level);
            let found = self.linked.iter().find_map(|&e| {
                let e_in = quantified.contains(&e);
                let e_outside = self.gen_level(e) <= level;
                self.vars[e.0 as usize]
                    .links
                    .iter()
                    .position(|l| {
                        let call_in = matches!(
                            self.row_parts(&l.target).2,
                            Some(Ty::Var(t)) if quantified.contains(&t)
                        );
                        e_in || (call_in && e_outside)
                    })
                    .map(|i| (e, i))
            });
            let Some((e, i)) = found else {
                // A task row created deeper than `level` that was not collapsed reaches no type
                // that outlives this generalization: its labels are included, and it can't grow.
                let vars = &self.vars;
                self.linked
                    .retain(|v| vars[v.0 as usize].pinned || vars[v.0 as usize].level <= level);
                return Ok(());
            };
            let l = self.vars[e.0 as usize].links.remove(i);
            // A link to a row ending in `e` itself holds already.
            if self.row_parts(&l.target).2 == Some(Ty::Var(e)) {
                continue;
            }
            let task = Ty::Var(e);
            if let Err(err) = self.unify(info, &task, &l.target) {
                return Err((err, task, l.target, l.at));
            }
        }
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
            Ty::Fun(a, e, r) => {
                self.skolem_occurs(id, a) || self.skolem_occurs(id, e) || self.skolem_occurs(id, r)
            }
            // A user label's arguments are types (H2); a tail may be bound to a row with more.
            Ty::Row(_, u, tail) => {
                u.iter()
                    .flat_map(|u| &u.args)
                    .any(|x| self.skolem_occurs(id, x))
                    || tail.as_ref().is_some_and(|t| self.skolem_occurs(id, t))
            }
            Ty::Var(_) | Ty::Gen(_) | Ty::RowGen(_) => false,
        }
    }

    /// A skolem in `t` introduced deeper than `level`, if any.
    fn escaping_skolem(&self, t: &Ty, level: u32) -> Option<Ty> {
        match &*self.head(t) {
            Ty::Skolem(id, n) => {
                (self.skolems[*id as usize].level > level).then(|| Ty::Skolem(*id, n.clone()))
            }
            Ty::Con(_, xs) => xs.iter().find_map(|x| self.escaping_skolem(x, level)),
            Ty::Fun(a, e, r) => self
                .escaping_skolem(a, level)
                .or_else(|| self.escaping_skolem(e, level))
                .or_else(|| self.escaping_skolem(r, level)),
            // A user label's arguments are types (H2). Row skolems are level 0 and never escape,
            // but a tail may be bound to a row with more labels.
            Ty::Row(_, u, tail) => u
                .iter()
                .flat_map(|u| &u.args)
                .find_map(|x| self.escaping_skolem(x, level))
                .or_else(|| tail.as_ref().and_then(|t| self.escaping_skolem(t, level))),
            Ty::Var(_) | Ty::Gen(_) | Ty::RowGen(_) => None,
        }
    }

    /// Assumes skolem `id` is `t` until `restore_local`, checked as a GADT equation is (D1.5:
    /// a paused frame's instance, read from its locals' values). A refused equation binds
    /// nothing. A skolem an enclosing arm already equates is refused too, since rebinding it
    /// would drop that equation on restore; the guard is defensive: `assume_instance` zonks the
    /// locals' types first, so a bound skolem never reaches here today.
    pub(crate) fn assume(&mut self, info: &dyn ConInfo, id: u32, t: &Ty) -> Result<(), UnifyError> {
        if let Some(b) = self.skolems[id as usize].binding.clone() {
            return Err(UnifyError::Mismatch(self.zonk(&b), self.zonk(t)));
        }
        self.bind_skolem(info, id, t)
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
            Ty::Row(_, u, tail) => {
                u.iter().flat_map(|u| &u.args).any(|x| self.occurs(v, x))
                    || tail.as_ref().is_some_and(|t| self.occurs(v, t))
            }
            Ty::Skolem(..) | Ty::RowGen(_) => false,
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
            Ty::Row(_, u, tail) => {
                for x in u.iter().flat_map(|u| &u.args) {
                    self.lower_levels(x, level);
                }
                if let Some(tail) = tail {
                    self.lower_levels(tail, level);
                }
            }
            Ty::Skolem(..) | Ty::RowGen(_) => {}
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
                if !info.con_structural(n) {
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
                if !info.con_structural(n) {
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
