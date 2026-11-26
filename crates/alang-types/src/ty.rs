//! Types used during inference, and the store that owns unification variables and skolems.

use std::ops::Deref;
use std::rc::Rc;

use alang_syntax::AstPath;

use crate::effects::Labels;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TvId(pub u32);

/// A user effect label: the effect's (full) name and its type arguments (V7, H2).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ULabel {
    pub name: String,
    pub args: Vec<Ty>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Ty {
    /// A unification variable; its binding lives in `Tvs`.
    Var(TvId),
    /// A rigid type variable from an annotation's `forall`. The name is what the user wrote and is
    /// used only for printing; identity is the id.
    Skolem(u32, String),
    /// The i-th quantified variable of a `Scheme`. Never appears outside a scheme body.
    Gen(u32),
    /// The i-th quantified row variable of a `Scheme`. Only a row's tail.
    RowGen(u32),
    Con(String, Vec<Ty>),
    /// Functions are curried: one argument, the effect row of applying it, one result.
    Fun(Box<Ty>, Box<Ty>, Box<Ty>),
    /// An effect row: builtin labels, user labels (sorted by name, unique in this node), and a
    /// tail. `None` is a closed row; otherwise the tail is an unbound row variable, a row skolem
    /// or a `RowGen`, never another row (`open_row` and `zonk` flatten).
    Row(Labels, Vec<ULabel>, Option<Box<Ty>>),
}

impl Ty {
    pub fn con(name: &str) -> Ty {
        Ty::Con(name.to_string(), vec![])
    }

    pub fn app(name: &str, args: Vec<Ty>) -> Ty {
        Ty::Con(name.to_string(), args)
    }

    /// A pure function: its row is closed and empty.
    pub fn fun(arg: Ty, res: Ty) -> Ty {
        Ty::arrow(arg, Ty::pure_row(), res)
    }

    pub fn arrow(arg: Ty, row: Ty, res: Ty) -> Ty {
        Ty::Fun(Box::new(arg), Box::new(row), Box::new(res))
    }

    pub fn pure_row() -> Ty {
        Ty::Row(Labels::EMPTY, Vec::new(), None)
    }

    pub fn closed_row(labels: Labels) -> Ty {
        Ty::Row(labels, Vec::new(), None)
    }

    /// `[labels | tail]`. A tail that is itself a row is merged in.
    pub fn open_row(labels: Labels, tail: Ty) -> Ty {
        Ty::open_row_with(labels, Vec::new(), tail)
    }

    /// `[labels user | tail]`. A tail that is itself a row is merged in: builtins by union, user
    /// labels by name. When a name repeats, the first along the chain is kept: it is the
    /// innermost handler's, and runtime semantics are innermost-wins (H2).
    pub fn open_row_with(labels: Labels, user: Vec<ULabel>, tail: Ty) -> Ty {
        match tail {
            Ty::Row(more, more_user, t) => {
                Ty::Row(labels.union(more), merge_labels(user, more_user), t)
            }
            t => Ty::Row(labels, normalize_labels(user), Some(Box::new(t))),
        }
    }

    /// `(-> a b c)` as `a -> (b -> c)`. With no arguments this is just `res`.
    pub fn fun_n(args: Vec<Ty>, res: Ty) -> Ty {
        args.into_iter().rev().fold(res, |acc, a| Ty::fun(a, acc))
    }

    pub fn int() -> Ty {
        Ty::con("Int")
    }

    pub fn float() -> Ty {
        Ty::con("Float")
    }

    pub fn bool() -> Ty {
        Ty::con("Bool")
    }

    pub fn char() -> Ty {
        Ty::con("Char")
    }

    pub fn string() -> Ty {
        Ty::con("String")
    }

    pub fn bytes() -> Ty {
        Ty::con("Bytes")
    }

    pub fn unit() -> Ty {
        Ty::con("Unit")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SchemeVar {
    /// Name used when printing the scheme.
    pub name: String,
    /// Instantiations of this variable must be first-order types.
    pub first_order: bool,
    /// Instantiations must be sendable: no Ref or Array anywhere in them (spec §4.2).
    pub sendable: bool,
}

/// A type quantified over `vars` and `rows` row variables; the body refers to them as `Gen(i)`
/// and `RowGen(j)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scheme {
    pub vars: Vec<SchemeVar>,
    /// How many `RowGen`s the body uses.
    pub rows: u32,
    /// The `RowGen`s that are task rows (H9): rows of thunks that run on another task, which
    /// may hold no user label. Sorted, unique. A scheme never holds a link (H24).
    pub task_rows: Vec<u32>,
    pub ty: Ty,
}

impl Scheme {
    /// `self` with a task-row flag kept only on rows that occur in some arrow's argument type
    /// (H24). A row that occurs only in result or latent positions can't carry effects into a
    /// thunk that is spawned (parametricity): it is a caller's row that sharing (H24) made the
    /// wrapper's task row, and flagging it would spread to every transitive caller. Within one
    /// recursive group the flag may still pass through a shared variable before this runs.
    pub(crate) fn keep_argument_task_rows(mut self) -> Scheme {
        if !self.task_rows.is_empty() {
            let args = argument_rows(&self.ty);
            self.task_rows.retain(|j| args.contains(j));
        }
        self
    }

    pub fn mono(ty: Ty) -> Scheme {
        Scheme {
            vars: vec![],
            rows: 0,
            task_rows: vec![],
            ty,
        }
    }
}

/// The `RowGen`s that occur inside some arrow's argument type in `t` (nested arrows
/// included), or anywhere in a data type's or user label's arguments.
pub(crate) fn argument_rows(t: &Ty) -> Vec<u32> {
    fn go(t: &Ty, in_arg: bool, out: &mut Vec<u32>) {
        match t {
            Ty::Fun(a, e, r) => {
                go(a, true, out);
                go(e, in_arg, out);
                go(r, in_arg, out);
            }
            // A data type or effect may hold its argument in an argument position of a field
            // or operation, so every such argument counts (conservatively).
            Ty::Con(_, xs) => xs.iter().for_each(|x| go(x, true, out)),
            Ty::Row(_, u, tail) => {
                u.iter()
                    .flat_map(|u| &u.args)
                    .for_each(|x| go(x, true, out));
                if let Some(tail) = tail {
                    go(tail, in_arg, out);
                }
            }
            Ty::RowGen(j) if in_arg && !out.contains(j) => out.push(*j),
            _ => {}
        }
    }
    let mut out = Vec::new();
    go(t, false, &mut out);
    out
}

/// Printable names for generated type variables: a..z, then a1..z1, a2...
pub fn letter_name(i: usize) -> String {
    let c = (b'a' + (i % 26) as u8) as char;
    if i < 26 {
        c.to_string()
    } else {
        format!("{c}{}", i / 26)
    }
}

/// User labels sorted by name, keeping the first of each name. Allocation-free when already so
/// (always, for the common case of none or one).
pub(crate) fn normalize_labels(mut user: Vec<ULabel>) -> Vec<ULabel> {
    if user.len() > 1 && !user.is_sorted_by(|a, b| a.name < b.name) {
        user.sort_by(|a, b| a.name.cmp(&b.name));
        user.dedup_by(|later, first| later.name == first.name);
    }
    user
}

/// `first` and the labels of `second` whose names `first` lacks, sorted by name.
pub(crate) fn merge_labels(mut first: Vec<ULabel>, second: Vec<ULabel>) -> Vec<ULabel> {
    if second.is_empty() {
        return normalize_labels(first);
    }
    if first.is_empty() {
        return normalize_labels(second);
    }
    for l in second {
        if !first.iter().any(|f| f.name == l.name) {
            first.push(l);
        }
    }
    normalize_labels(first)
}

/// `f` applied to every argument of every label.
pub(crate) fn map_labels(user: &[ULabel], mut f: impl FnMut(&Ty) -> Ty) -> Vec<ULabel> {
    user.iter()
        .map(|u| ULabel {
            name: u.name.clone(),
            args: u.args.iter().map(&mut f).collect(),
        })
        .collect()
}

/// Replaces `Gen(i)` with `args[i]`; `RowGen`s are left alone.
pub fn subst_gen(t: &Ty, args: &[Ty]) -> Ty {
    subst_scheme(t, args, &[])
}

/// Replaces `Gen(i)` with `args[i]` and `RowGen(j)` with `rows[j]` (when `rows` is long
/// enough), flattening rows.
pub fn subst_scheme(t: &Ty, args: &[Ty], rows: &[Ty]) -> Ty {
    match t {
        Ty::Gen(i) => args[*i as usize].clone(),
        Ty::RowGen(j) => rows.get(*j as usize).cloned().unwrap_or_else(|| t.clone()),
        Ty::Con(n, xs) => Ty::Con(
            n.clone(),
            xs.iter().map(|x| subst_scheme(x, args, rows)).collect(),
        ),
        Ty::Fun(a, e, r) => Ty::arrow(
            subst_scheme(a, args, rows),
            subst_scheme(e, args, rows),
            subst_scheme(r, args, rows),
        ),
        Ty::Row(l, u, None) => Ty::Row(*l, map_labels(u, |x| subst_scheme(x, args, rows)), None),
        Ty::Row(l, u, Some(tail)) => Ty::open_row_with(
            *l,
            map_labels(u, |x| subst_scheme(x, args, rows)),
            subst_scheme(tail, args, rows),
        ),
        Ty::Var(_) | Ty::Skolem(..) => t.clone(),
    }
}

#[derive(Debug, Clone)]
pub(crate) struct VarSlot {
    /// Shared, so that `Tvs::head` can hand it out without copying or borrowing the store. (`Rc`
    /// makes `Tvs` single-threaded; switch to `Arc` if a store must cross threads.)
    pub(crate) binding: Option<Rc<Ty>>,
    /// Let-nesting level at which the variable was created (lowered by unification).
    pub(crate) level: u32,
    pub(crate) first_order: bool,
    /// `Some(origin)` when the type must be sendable; `origin` names the binding that requires
    /// it, for messages (empty when unknown).
    pub(crate) sendable: Option<String>,
    /// A row variable (it only ever stands for, or is bound to, an effect row).
    pub(crate) row: bool,
    /// Set for a task row (H9): a row variable that may hold no user label, because its thunk
    /// runs on another task.
    pub(crate) task_row: Option<TaskFlag>,
    /// Rows that must include this row's labels (H23): a task row's thunk effects are the
    /// starting call's. Only task rows have links, and only during inference (H24).
    pub(crate) links: Vec<Link>,
    /// A pinned row variable (H37): the context row of a reference to a member of the group
    /// being checked, whose labels `close_group` adds later. It keeps its level, so the labels
    /// unified into it keep theirs, but it is never generalized (`gen_level` is 0), so every
    /// copy of it shares the labels added later. The flag passes to the tail it is bound to.
    pub(crate) pinned: bool,
}

/// The flag on a task row (H9).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct TaskFlag {
    /// The binding whose thunk it is, for messages.
    pub(crate) origin: String,
}

/// A task row's inclusion in the row of the call that starts the task (H23).
#[derive(Debug, Clone)]
pub(crate) struct Link {
    /// The call row (a variable when made; it may be bound since).
    pub(crate) target: Ty,
    /// Where the call is, for a diagnostic when the link collapses (H24).
    pub(crate) at: AstPath,
}

#[derive(Debug, Clone)]
pub(crate) struct SkolemSlot {
    pub(crate) first_order: bool,
    /// `Some(origin)` when the type must be sendable; `origin` names the binding that requires
    /// it, for messages (empty when unknown).
    pub(crate) sendable: Option<String>,
    /// Whether the first-order flag may be set. True for annotation skolems, whose flag flows into
    /// the definition's scheme; false for skolems introduced by patterns, which stand for a type
    /// chosen elsewhere and so can never be required to be first-order.
    pub(crate) flaggable: bool,
    /// Let-level of the scope that introduced the skolem. A variable of a shallower level may not
    /// be bound to a type containing it (the escape check).
    pub(crate) level: u32,
    /// A local type equation (from a GADT match arm) currently in force.
    pub(crate) binding: Option<Rc<Ty>>,
    /// A rigid row variable.
    pub(crate) row: bool,
    /// A task row (H9), as on `VarSlot`. Only `flaggable` (annotation) row skolems take it; the
    /// flag flows into the definition's scheme.
    pub(crate) task_row: Option<TaskFlag>,
}

/// Owns every unification variable and skolem of one checking session.
#[derive(Debug, Clone, Default)]
pub struct Tvs {
    pub(crate) vars: Vec<VarSlot>,
    pub(crate) skolems: Vec<SkolemSlot>,
    /// Skolems bound by local equations, in binding order; undone by `restore_local`.
    pub(crate) eq_log: Vec<u32>,
    /// Pattern skolems made first-order by an equation on a first-order skolem, in order; the
    /// flag is a fact only while the equation holds, so `restore_local` clears it again.
    pub(crate) forced_log: Vec<u32>,
    /// While set, unbound variables of a lower level may not be bound (a GADT refinement is in force).
    pub(crate) floor: Option<u32>,
    /// Inside `unify_refining`: unbound skolems may be bound, as local equations.
    pub(crate) refining: bool,
    /// Inclusions a task row's binding requires (H23), made once the unification that bound it
    /// is done: the row's labels, its rigid tail (if any), and the row that must include them.
    pub(crate) pending_links: Vec<(Labels, Option<Ty>, Ty)>,
    /// Row variables that were given links, some maybe bound since (`collapse_links`).
    pub(crate) linked: Vec<TvId>,
    /// Row variables that were pinned (H37), some maybe bound since (`unpin_all`).
    pub(crate) pinned: Vec<TvId>,
}

/// Refinement state saved when a match arm starts and restored when it ends.
#[derive(Debug, Clone, Copy)]
pub struct LocalMark {
    log: usize,
    forced: usize,
    floor: Option<u32>,
}

impl Tvs {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn fresh(&mut self, level: u32) -> Ty {
        self.fresh_with(level, false)
    }

    pub fn fresh_with(&mut self, level: u32, first_order: bool) -> Ty {
        let id = TvId(self.vars.len() as u32);
        self.vars.push(VarSlot {
            binding: None,
            level,
            first_order,
            sendable: None,
            row: false,
            task_row: None,
            links: Vec::new(),
            pinned: false,
        });
        Ty::Var(id)
    }

    /// A fresh row variable at `level`.
    pub fn fresh_row(&mut self, level: u32) -> Ty {
        let id = TvId(self.vars.len() as u32);
        self.vars.push(VarSlot {
            binding: None,
            level,
            first_order: false,
            sendable: None,
            row: true,
            task_row: None,
            links: Vec::new(),
            pinned: false,
        });
        Ty::Var(id)
    }

    /// A rigid row variable from an annotation's `forall` (level 0: it can never escape). It may
    /// be flagged as a task row (H9); the flag flows into the definition's scheme.
    pub fn fresh_row_skolem(&mut self, name: &str) -> Ty {
        let id = self.skolems.len() as u32;
        self.skolems.push(SkolemSlot {
            first_order: false,
            sendable: None,
            flaggable: true,
            level: 0,
            binding: None,
            row: true,
            task_row: None,
        });
        Ty::Skolem(id, name.to_string())
    }

    pub fn is_row_var(&self, v: TvId) -> bool {
        self.vars[v.0 as usize].row
    }

    /// Whether `t` (after following bindings) is a row: a `Row`, or a row variable or skolem.
    pub fn is_row(&self, t: &Ty) -> bool {
        match &*self.head(t) {
            Ty::Row(..) | Ty::RowGen(_) => true,
            Ty::Var(v) => self.vars[v.0 as usize].row,
            Ty::Skolem(id, _) => self.skolems[*id as usize].row,
            _ => false,
        }
    }

    /// A row's builtin labels, user labels and unbound tail (a row variable or skolem),
    /// following bindings. User labels are concatenated along the chain, outermost first, without
    /// removing repeated names: merging them is `unify_rows`'s job (H2).
    pub fn row_parts(&self, t: &Ty) -> (Labels, Vec<ULabel>, Option<Ty>) {
        let mut labels = Labels::EMPTY;
        let mut user: Vec<ULabel> = Vec::new();
        let mut cur = self.resolve(t);
        loop {
            match cur {
                Ty::Row(l, u, tail) => {
                    labels = labels.union(l);
                    if user.is_empty() {
                        user = u;
                    } else {
                        user.extend(u);
                    }
                    match tail {
                        None => return (labels, user, None),
                        Some(tail) => cur = self.resolve(&tail),
                    }
                }
                t @ (Ty::Var(_) | Ty::Skolem(..) | Ty::RowGen(_)) => {
                    return (labels, user, Some(t));
                }
                other => panic!("not a row: {other:?}"),
            }
        }
    }

    /// A skolem for an annotation's type variable (level 0: it can never escape). It may be
    /// flagged first-order; the flag flows into the definition's scheme.
    pub fn fresh_skolem(&mut self, name: &str) -> Ty {
        self.push_skolem(name, 0, true)
    }

    /// A skolem introduced at `level` by a pattern, e.g. an existential type unpacked by a match
    /// arm. It is never first-order (unless an equation binds it to a first-order type).
    pub fn fresh_skolem_at(&mut self, name: &str, level: u32) -> Ty {
        self.push_skolem(name, level, false)
    }

    fn push_skolem(&mut self, name: &str, level: u32, flaggable: bool) -> Ty {
        let id = self.skolems.len() as u32;
        self.skolems.push(SkolemSlot {
            first_order: false,
            sendable: None,
            flaggable,
            level,
            binding: None,
            row: false,
            task_row: None,
        });
        Ty::Skolem(id, name.to_string())
    }

    pub fn skolem_level(&self, id: u32) -> u32 {
        self.skolems[id as usize].level
    }

    pub fn level(&self, v: TvId) -> u32 {
        self.vars[v.0 as usize].level
    }

    /// The level that decides whether `v` is generalized: 0 for a pinned row variable (H37),
    /// which is never generalized, and its level otherwise.
    pub fn gen_level(&self, v: TvId) -> u32 {
        let slot = &self.vars[v.0 as usize];
        if slot.pinned { 0 } else { slot.level }
    }

    /// Pins the unbound row variable `v` (H37).
    pub(crate) fn pin(&mut self, v: TvId) {
        let slot = &mut self.vars[v.0 as usize];
        if !slot.pinned {
            slot.pinned = true;
            self.pinned.push(v);
        }
    }

    pub(crate) fn is_pinned(&self, v: TvId) -> bool {
        self.vars[v.0 as usize].pinned
    }

    /// Lowers the unbound pinned row variables of `t` to `level` (H37): a generalization at
    /// `level` leaves them unquantified, so they stay free in the environment through its scheme
    /// and must not be deeper than it, or the escape and floor checks, and a later sibling's
    /// generalization, would trust a level the environment does not have.
    pub(crate) fn lower_pinned(&mut self, t: &Ty, level: u32) {
        let mut rows = Vec::new();
        self.free_row_vars(t, &mut rows);
        for v in rows {
            if self.is_pinned(v) && self.level(v) > level {
                self.lower_levels(&Ty::Var(v), level);
            }
        }
    }

    /// Ends pinning (H37, at a group's close): every pinned variable that is still unbound gets
    /// level 0, as the shared row it stands in for had, and loses its flag.
    pub(crate) fn unpin_all(&mut self) {
        for v in std::mem::take(&mut self.pinned) {
            let slot = &mut self.vars[v.0 as usize];
            if slot.binding.is_none() {
                slot.level = 0;
            }
            slot.pinned = false;
        }
    }

    pub fn var_first_order(&self, v: TvId) -> bool {
        self.vars[v.0 as usize].first_order
    }

    pub fn skolem_first_order(&self, id: u32) -> bool {
        self.skolems[id as usize].first_order
    }

    /// Follows variable bindings and local skolem equations at the top of `t` only.
    pub fn resolve(&self, t: &Ty) -> Ty {
        (*self.head(t)).clone()
    }

    /// `resolve` without copying: the head is `t` itself or a binding, shared. It does not borrow
    /// the store, so the caller may mutate it while walking the head's children.
    pub(crate) fn head<'a>(&self, t: &'a Ty) -> Head<'a> {
        let mut cur = Head::Here(t);
        loop {
            let next = match &*cur {
                Ty::Var(v) => self.vars[v.0 as usize].binding.clone(),
                Ty::Skolem(id, _) => self.skolems[*id as usize].binding.clone(),
                _ => None,
            };
            match next {
                Some(b) => cur = Head::Bound(b),
                None => return cur,
            }
        }
    }

    pub fn local_mark(&self) -> LocalMark {
        LocalMark {
            log: self.eq_log.len(),
            forced: self.forced_log.len(),
            floor: self.floor,
        }
    }

    /// Undoes the local equations added since `m`, and restores the floor.
    pub fn restore_local(&mut self, m: LocalMark) {
        while self.eq_log.len() > m.log {
            let id = self.eq_log.pop().expect("the log is longer than the mark");
            self.skolems[id as usize].binding = None;
        }
        while self.forced_log.len() > m.forced {
            let id = self
                .forced_log
                .pop()
                .expect("the log is longer than the mark");
            self.skolems[id as usize].first_order = false;
        }
        self.floor = m.floor;
    }

    /// Substitutes all bound variables, recursively.
    pub fn zonk(&self, t: &Ty) -> Ty {
        match &*self.head(t) {
            Ty::Con(n, xs) => Ty::Con(n.clone(), xs.iter().map(|x| self.zonk(x)).collect()),
            // An arrow's row is always a `Row` once zonked: a bare tail `e` becomes `[| e]`.
            Ty::Fun(a, e, r) => Ty::arrow(
                self.zonk(a),
                Ty::open_row(Labels::EMPTY, self.zonk(e)),
                self.zonk(r),
            ),
            Ty::Row(l, u, Some(tail)) => {
                Ty::open_row_with(*l, map_labels(u, |x| self.zonk(x)), self.zonk(tail))
            }
            Ty::Row(l, u, None) if !u.is_empty() => {
                Ty::Row(*l, map_labels(u, |x| self.zonk(x)), None)
            }
            other => other.clone(),
        }
    }

    /// Whether `t`, an unbound row variable or row skolem, is a task row (H9).
    pub(crate) fn is_task_row(&self, t: &Ty) -> bool {
        match t {
            Ty::Var(v) => self.vars[v.0 as usize].task_row.is_some(),
            Ty::Skolem(id, _) => self.skolems[*id as usize].task_row.is_some(),
            _ => false,
        }
    }

    /// The positions of the task rows in `rows`, a scheme's quantified rows in `RowGen` order.
    pub(crate) fn task_rows_of(&self, rows: &[Ty]) -> Vec<u32> {
        (0..rows.len() as u32)
            .filter(|j| self.is_task_row(&rows[*j as usize]))
            .collect()
    }

    /// Links `task` (an unbound task row) to the call row `target` (H23), made at `at`.
    pub(crate) fn link(&mut self, task: TvId, target: Ty, at: AstPath) {
        self.vars[task.0 as usize].links.push(Link { target, at });
        if !self.linked.contains(&task) {
            self.linked.push(task);
        }
    }

    pub fn var_sendable(&self, v: TvId) -> bool {
        self.vars[v.0 as usize].sendable.is_some()
    }

    pub fn skolem_sendable(&self, id: u32) -> bool {
        self.skolems[id as usize].sendable.is_some()
    }

    /// Instantiates a scheme with fresh variables at `level`. Also returns the instantiation, one
    /// type per scheme variable; typed Core records it.
    pub fn instantiate(&mut self, s: &Scheme, level: u32) -> (Ty, Vec<Ty>) {
        self.instantiate_from(s, level, "")
    }

    /// `instantiate`, recording `origin` (the binding's name) on the variables that must be
    /// sendable, so that a violation can name it.
    pub fn instantiate_from(&mut self, s: &Scheme, level: u32, origin: &str) -> (Ty, Vec<Ty>) {
        let (t, inst, _) = self.instantiate_with_rows(s, level, origin);
        (t, inst)
    }

    /// `instantiate_from`, also returning the fresh row variables, one per `RowGen`.
    pub(crate) fn instantiate_with_rows(
        &mut self,
        s: &Scheme,
        level: u32,
        origin: &str,
    ) -> (Ty, Vec<Ty>, Vec<Ty>) {
        let (inst, rows) = self.instantiate_vars(s, level, origin);
        let t = subst_scheme(&s.ty, &inst, &rows);
        (self.open_spine(t, level), inst, rows)
    }

    /// Fresh variables for a scheme's type variables (with its flags) and row variables, for a
    /// caller that substitutes parts of it itself (a constructor's fields and result).
    pub fn instantiate_vars(&mut self, s: &Scheme, level: u32, origin: &str) -> (Vec<Ty>, Vec<Ty>) {
        let inst: Vec<Ty> = s
            .vars
            .iter()
            .map(|v| {
                let t = self.fresh_with(level, v.first_order);
                if v.sendable
                    && let Ty::Var(id) = &t
                {
                    self.vars[id.0 as usize].sendable = Some(origin.to_string());
                }
                t
            })
            .collect();
        let rows: Vec<Ty> = (0..s.rows).map(|_| self.fresh_row(level)).collect();
        for j in &s.task_rows {
            let Ty::Var(id) = &rows[*j as usize] else {
                unreachable!("a fresh row is a variable")
            };
            self.vars[id.0 as usize].task_row = Some(TaskFlag {
                origin: origin.to_string(),
            });
        }
        (inst, rows)
    }

    /// Gives every closed row on `t`'s result spine a fresh tail (Koka's "open"): a function
    /// with effects L may be used where L and more are allowed. Argument positions are left
    /// alone. Bindings are followed (an arrow reached through a bound variable, or a row
    /// variable bound to a closed row, is opened too), but never changed: opening builds new
    /// arrow nodes. An unbound variable is not a function yet, and is left alone.
    pub fn open_spine(&mut self, t: Ty, level: u32) -> Ty {
        self.open_spine_changed(&t, level).unwrap_or(t)
    }

    /// `open_spine`, or `None` when nothing on the spine is closed.
    fn open_spine_changed(&mut self, t: &Ty, level: u32) -> Option<Ty> {
        let Ty::Fun(a, e, r) = self.resolve(t) else {
            return None;
        };
        let opened_row = match self.row_parts(&e) {
            (l, u, None) => Some(Ty::open_row_with(l, u, self.fresh_row(level))),
            (_, _, Some(_)) => None,
        };
        let opened_res = self.open_spine_changed(&r, level);
        if opened_row.is_none() && opened_res.is_none() {
            return None;
        }
        Some(Ty::Fun(
            a,
            opened_row.map_or(e, Box::new),
            opened_res.map_or(r, Box::new),
        ))
    }

    /// Gives the first `n` rows on `t`'s result spine fresh variables, following bindings. Those
    /// arrows are a syntactic lambda's partial applications, which are pure, so a use need not
    /// share their rows with the definition or with other uses. Stops early at a non-function.
    pub fn refresh_spine(&mut self, t: &Ty, n: usize, level: u32) -> Ty {
        if n == 0 {
            return t.clone();
        }
        match self.resolve(t) {
            Ty::Fun(a, _, r) => {
                let e = self.fresh_row(level);
                let r = self.refresh_spine(&r, n - 1, level);
                Ty::Fun(a, Box::new(e), Box::new(r))
            }
            _ => t.clone(),
        }
    }

    /// The row of the arrow `n` arrows down `t`'s spine (0 = the outermost). None when the
    /// spine is shorter.
    pub fn spine_row(&self, t: &Ty, n: usize) -> Option<Ty> {
        match self.resolve(t) {
            Ty::Fun(_, e, _) if n == 0 => Some(*e),
            Ty::Fun(_, _, r) => self.spine_row(&r, n - 1),
            _ => None,
        }
    }

    /// `t` with the row of the arrow `n` arrows down its spine replaced by `with`. None when
    /// the spine is shorter.
    pub fn replace_spine_row(&self, t: &Ty, n: usize, with: &Ty) -> Option<Ty> {
        match self.resolve(t) {
            Ty::Fun(a, _, r) if n == 0 => Some(Ty::Fun(a, Box::new(with.clone()), r)),
            Ty::Fun(a, e, r) => {
                let r = self.replace_spine_row(&r, n - 1, with)?;
                Some(Ty::Fun(a, e, Box::new(r)))
            }
            _ => None,
        }
    }

    /// Unbound *type* variables of `t`, in order of first occurrence.
    pub fn free_vars(&self, t: &Ty, out: &mut Vec<TvId>) {
        match &*self.head(t) {
            Ty::Var(v) => {
                if !self.vars[v.0 as usize].row && !out.contains(v) {
                    out.push(*v);
                }
            }
            Ty::Con(_, xs) => {
                for x in xs {
                    self.free_vars(x, out);
                }
            }
            Ty::Fun(a, e, r) => {
                self.free_vars(a, out);
                self.free_vars(e, out);
                self.free_vars(r, out);
            }
            // A user label's arguments are types (H2).
            Ty::Row(_, u, tail) => {
                for x in u.iter().flat_map(|u| &u.args) {
                    self.free_vars(x, out);
                }
                if let Some(tail) = tail {
                    self.free_vars(tail, out);
                }
            }
            Ty::Skolem(..) | Ty::RowGen(_) => {}
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Unbound row variables of `t`, in order of first occurrence.
    pub fn free_row_vars(&self, t: &Ty, out: &mut Vec<TvId>) {
        match &*self.head(t) {
            Ty::Var(v) => {
                if self.vars[v.0 as usize].row && !out.contains(v) {
                    out.push(*v);
                }
            }
            Ty::Con(_, xs) => xs.iter().for_each(|x| self.free_row_vars(x, out)),
            Ty::Fun(a, e, r) => {
                self.free_row_vars(a, out);
                self.free_row_vars(e, out);
                self.free_row_vars(r, out);
            }
            Ty::Row(_, u, tail) => {
                for x in u.iter().flat_map(|u| &u.args) {
                    self.free_row_vars(x, out);
                }
                if let Some(tail) = tail {
                    self.free_row_vars(tail, out);
                }
            }
            Ty::Skolem(..) | Ty::RowGen(_) => {}
            Ty::Gen(_) => unreachable!("Gen outside a scheme"),
        }
    }

    /// Unbound row variables of `t` created deeper than `level`, never a pinned one (H37).
    pub fn quantifiable_rows(&self, t: &Ty, level: u32) -> Vec<TvId> {
        let mut out = Vec::new();
        self.free_row_vars(t, &mut out);
        out.into_iter()
            .filter(|v| self.gen_level(*v) > level)
            .collect()
    }

    /// Unbound variables of `t` created deeper than `level`, in order of first occurrence.
    pub fn quantifiable(&self, t: &Ty, level: u32) -> Vec<TvId> {
        let mut fv = Vec::new();
        self.free_vars(t, &mut fv);
        fv.into_iter().filter(|v| self.level(*v) > level).collect()
    }

    /// Quantifies exactly `vars` (named a, b, ... in order, keeping their first-order flags) as
    /// `Gen(0..)`, and the row variables `rows` as `RowGen(0..)`.
    pub fn close_over(&self, t: &Ty, vars: &[TvId], rows: &[TvId]) -> Scheme {
        let t = self.zonk(t);
        let scheme_vars = vars
            .iter()
            .enumerate()
            .map(|(i, v)| SchemeVar {
                name: letter_name(i),
                first_order: self.var_first_order(*v),
                sendable: self.var_sendable(*v),
            })
            .collect();
        let row_tys: Vec<Ty> = rows.iter().map(|v| Ty::Var(*v)).collect();
        Scheme {
            vars: scheme_vars,
            rows: rows.len() as u32,
            task_rows: self.task_rows_of(&row_tys),
            ty: replace_vars(&t, vars, rows),
        }
        .keep_argument_task_rows()
    }

    /// Quantifies the unbound type and row variables of `t` created deeper than `level`.
    pub fn generalize(&self, t: &Ty, level: u32) -> Scheme {
        let q = self.quantifiable(t, level);
        let qr = self.quantifiable_rows(t, level);
        self.close_over(t, &q, &qr)
    }
}

/// Replaces each variable in `quantified` with `Gen(its index)`, and each row variable in `rows`
/// with `RowGen(its index)`. `t` must already be zonked.
fn replace_vars(t: &Ty, quantified: &[TvId], rows: &[TvId]) -> Ty {
    match t {
        Ty::Var(v) => {
            if let Some(i) = quantified.iter().position(|q| q == v) {
                Ty::Gen(i as u32)
            } else if let Some(j) = rows.iter().position(|q| q == v) {
                Ty::RowGen(j as u32)
            } else {
                t.clone()
            }
        }
        Ty::Con(n, xs) => Ty::Con(
            n.clone(),
            xs.iter()
                .map(|x| replace_vars(x, quantified, rows))
                .collect(),
        ),
        Ty::Fun(a, e, r) => Ty::arrow(
            replace_vars(a, quantified, rows),
            replace_vars(e, quantified, rows),
            replace_vars(r, quantified, rows),
        ),
        Ty::Row(l, u, None) => Ty::Row(
            *l,
            map_labels(u, |x| replace_vars(x, quantified, rows)),
            None,
        ),
        Ty::Row(l, u, Some(tail)) => Ty::open_row_with(
            *l,
            map_labels(u, |x| replace_vars(x, quantified, rows)),
            replace_vars(tail, quantified, rows),
        ),
        Ty::Skolem(..) | Ty::Gen(_) | Ty::RowGen(_) => t.clone(),
    }
}

/// The head of a type after following bindings: see `Tvs::head`.
pub(crate) enum Head<'a> {
    /// The type passed in, which was not bound.
    Here(&'a Ty),
    /// A binding it led to.
    Bound(Rc<Ty>),
}

impl Deref for Head<'_> {
    type Target = Ty;

    fn deref(&self) -> &Ty {
        match self {
            Head::Here(t) => t,
            Head::Bound(t) => t,
        }
    }
}
