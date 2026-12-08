//! Effect labels (V3). Rows themselves are `Ty::Row`; this is the label set.

use std::collections::BTreeSet;
use std::fmt;

use crate::builtins::HEAP_READS;
use crate::core::Core;
use crate::env::{Env, OPAQUE_TYPES};
use crate::ty::{Scheme, Tvs, Ty, ULabel, merge_labels, subst_gen, subst_scheme};

/// A set of built-in effect labels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct Labels(u8);

impl Labels {
    pub const EMPTY: Labels = Labels(0);
    pub const IO: Labels = Labels(1);
    pub const ST: Labels = Labels(2);
    pub const EXN: Labels = Labels(4);
    pub const DIV: Labels = Labels(8);
    pub const ASYNC: Labels = Labels(16);
    pub const ALL: Labels = Labels(31);

    /// Every label with its name, in canonical order (printing and hashing).
    pub const NAMED: [(&'static str, Labels); 5] = [
        ("io", Labels::IO),
        ("st", Labels::ST),
        ("exn", Labels::EXN),
        ("div", Labels::DIV),
        ("async", Labels::ASYNC),
    ];

    pub fn from_name(name: &str) -> Option<Labels> {
        Self::NAMED
            .iter()
            .find(|(n, _)| *n == name)
            .map(|(_, l)| *l)
    }

    /// The names of the labels in the set, in canonical order.
    pub fn names(self) -> Vec<&'static str> {
        Self::NAMED
            .iter()
            .filter(|(_, l)| self.contains(*l))
            .map(|(n, _)| *n)
            .collect()
    }

    pub const fn union(self, other: Labels) -> Labels {
        Labels(self.0 | other.0)
    }

    pub fn minus(self, other: Labels) -> Labels {
        Labels(self.0 & !other.0)
    }

    /// The labels in both.
    pub fn intersect(self, other: Labels) -> Labels {
        Labels(self.0 & other.0)
    }

    /// Whether every label of `other` is in `self`.
    pub fn contains(self, other: Labels) -> bool {
        self.0 & other.0 == other.0
    }

    pub fn is_empty(self) -> bool {
        self.0 == 0
    }
}

impl fmt::Display for Labels {
    /// `[io exn]`, or `[]`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}]", self.names().join(" "))
    }
}

/// The label part of a row: builtin labels and user labels (H2). Operations on user labels go
/// by name; arguments of a shared name are unified by the caller before they are compared.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RowLabels {
    pub builtin: Labels,
    pub user: Vec<ULabel>,
}

impl RowLabels {
    pub fn new(builtin: Labels, user: Vec<ULabel>) -> RowLabels {
        RowLabels { builtin, user }
    }

    pub fn is_empty(&self) -> bool {
        self.builtin.is_empty() && self.user.is_empty()
    }

    fn has_name(&self, name: &str) -> bool {
        self.user.iter().any(|u| u.name == name)
    }

    /// Labels of `self` whose builtin bit / user name is not in `other`.
    pub fn minus(&self, other: &RowLabels) -> RowLabels {
        let user = if other.user.is_empty() {
            self.user.clone()
        } else {
            self.user
                .iter()
                .filter(|u| !other.has_name(&u.name))
                .cloned()
                .collect()
        };
        RowLabels {
            builtin: self.builtin.minus(other.builtin),
            user,
        }
    }

    /// By name; keeps `self`'s arguments on a clash.
    pub fn union(&self, other: &RowLabels) -> RowLabels {
        RowLabels {
            builtin: self.builtin.union(other.builtin),
            user: merge_labels(self.user.clone(), other.user.clone()),
        }
    }

    /// Every builtin bit and user name of `other` is in `self`.
    pub fn contains(&self, other: &RowLabels) -> bool {
        self.builtin.contains(other.builtin) && other.user.iter().all(|u| self.has_name(&u.name))
    }

    /// Builtins in canonical order, then user names sorted.
    pub fn names(&self) -> Vec<String> {
        let mut user: Vec<String> = self.user.iter().map(|u| u.name.clone()).collect();
        user.sort();
        let mut out: Vec<String> = self.builtin.names().into_iter().map(String::from).collect();
        out.extend(user);
        out
    }

    /// `[self | tail]`, or the closed row `[self]`.
    pub fn into_row(self, tail: Option<Ty>) -> Ty {
        match tail {
            Some(t) => Ty::open_row_with(self.builtin, self.user, t),
            None => Ty::Row(self.builtin, merge_labels(self.user, Vec::new()), None),
        }
    }
}

fn row_labels(e: &Ty) -> Labels {
    match e {
        Ty::Row(l, _, _) => *l,
        _ => Labels::EMPTY,
    }
}

/// The labels on the rows of `t`'s result spine: what applying it to all its arguments may do.
pub(crate) fn spine_labels(t: &Ty) -> Labels {
    match t {
        Ty::Fun(_, e, r) => row_labels(e).union(spine_labels(r)),
        _ => Labels::EMPTY,
    }
}

/// The user labels on the rows of `t`'s result spine (cf. `spine_labels`), first of each name.
pub(crate) fn spine_user_labels(t: &Ty) -> Vec<ULabel> {
    let mut out = Vec::new();
    let mut cur = t;
    while let Ty::Fun(_, e, r) = cur {
        if let Ty::Row(_, u, _) = &**e {
            out = merge_labels(out, u.clone());
        }
        cur = r;
    }
    out
}

/// `s` with `div` removed from the rows on its result spine (`assume-total`, plan A11).
///
/// The claim covers the definition's own recursion, not its arguments: `div` also leaves the
/// rows of the functions the caller passes in (the rows in input positions), so an argument
/// that may diverge puts `div` in their tail, which the result spine shares. Nothing is
/// removed when an input holds a `div` that cannot go that way: in a closed row (no tail), or
/// under a type constructor's invariant parameter (a data type's covariant and contravariant
/// ones are followed; a built-in type's, cells included, count as invariant), or in an
/// effect label's arguments or its operations' signatures anywhere (they flow both ways), or
/// in a data type's constructor fields (`field_div_input`: never in the scheme at all). Nor
/// when an input may hand the definition a cell holding a function (`cell_input`): its own
/// read of that function has `div`, and the caller may have stored a closure that calls the
/// definition (Landin's knot).
pub fn strip_div(env: &Env, s: &Scheme) -> Scheme {
    fn without_div(e: &Ty) -> Ty {
        match e {
            Ty::Row(l, u, tail) => Ty::Row(l.minus(Labels::DIV), u.clone(), tail.clone()),
            other => other.clone(),
        }
    }
    fn has_div(t: &Ty) -> bool {
        match t {
            Ty::Fun(a, e, r) => has_div(a) || has_div(e) || has_div(r),
            Ty::Con(_, args) => args.iter().any(has_div),
            Ty::Row(l, u, _) => {
                l.contains(Labels::DIV) || u.iter().any(|x| x.args.iter().any(has_div))
            }
            _ => false,
        }
    }
    // `t` in an input position when `input`: its own rows there lose `div`; None when one of
    // them cannot (see above). A data type's argument is followed at its parameter's variance
    // (`data::strip_variances`): covariant at `t`'s polarity, contravariant at the other, and
    // an invariant one (or a row argument, or any built-in type's) is left as it is, None when
    // it holds `div` in an input position.
    fn inputs(env: &Env, t: &Ty, input: bool) -> Option<Ty> {
        Some(match t {
            Ty::Fun(a, e, r) => {
                let e = match &**e {
                    Ty::Row(l, _, None) if input && l.contains(Labels::DIV) => return None,
                    e if input => without_div(e),
                    e => e.clone(),
                };
                Ty::arrow(inputs(env, a, !input)?, e, inputs(env, r, input)?)
            }
            Ty::Con(n, args) => {
                let (Some(d), Some(vs)) = (env.data(n), crate::data::strip_variances(env, n))
                else {
                    if input && has_div(t) {
                        return None;
                    }
                    return Some(t.clone());
                };
                let mut out = Vec::with_capacity(args.len());
                for (i, x) in args.iter().enumerate() {
                    let row = d.row_params.get(i).copied().unwrap_or(true);
                    out.push(match vs.get(i).copied() {
                        Some((true, false)) if !row => inputs(env, x, input)?,
                        Some((false, true)) if !row => inputs(env, x, !input)?,
                        // Never occurs in a field: nothing goes through it.
                        Some((false, false)) if !row => x.clone(),
                        _ if input && has_div(x) => return None,
                        _ => x.clone(),
                    });
                }
                Ty::Con(n.clone(), out)
            }
            other => other.clone(),
        })
    }
    fn go(env: &Env, t: &Ty) -> Option<Ty> {
        match t {
            Ty::Fun(a, e, r) => Some(Ty::arrow(
                inputs(env, a, true)?,
                without_div(e),
                go(env, r)?,
            )),
            other => Some(other.clone()),
        }
    }
    // An operation's signature counts as the label's arguments: a handler hands its result
    // to the definition, and its arrows have every built-in label.
    fn label_div(env: &Env, t: &Ty) -> bool {
        match t {
            Ty::Fun(a, e, r) => label_div(env, a) || label_div(env, e) || label_div(env, r),
            Ty::Con(_, args) => args.iter().any(|x| label_div(env, x)),
            Ty::Row(_, u, _) => u.iter().any(|x| {
                x.args.iter().any(has_div)
                    || env.effect(&x.name).is_some_and(|e| {
                        e.ops
                            .iter()
                            .any(|op| op.params.iter().chain([&op.result]).any(has_div))
                    })
            }),
            _ => false,
        }
    }
    if label_div(env, &s.ty) || cell_input(env, &s.ty) || field_div_input(env, &s.ty) {
        return s.clone();
    }
    match go(env, &s.ty) {
        Some(ty) => Scheme { ty, ..s.clone() },
        None => s.clone(),
    }
}

/// Whether an input of a function of scheme type `t` (a parameter, or a label on a row of its
/// result spine) names a data type whose constructor fields, as written, hold `div`: a field
/// `(-> a (! [div] Int))` is a function the definition may call whose `div` no row variable
/// carries to the caller, like a closed `[div]` parameter row. Followed through the data types
/// and effects those fields name, existential and refining constructors' fields as written, and
/// a refining constructor's result arguments too: matching it hands the definition a value of
/// the caller's at that type.
fn field_div_input(env: &Env, t: &Ty) -> bool {
    let mut seen = Followed::default();
    let mut cur = t;
    while let Ty::Fun(a, e, r) = cur {
        if field_div(env, a, false, &mut seen) || field_div(env, e, false, &mut seen) {
            return true;
        }
        cur = r;
    }
    false
}

/// The data types and effects `field_div` has followed.
#[derive(Default)]
struct Followed {
    data: BTreeSet<String>,
    effects: BTreeSet<String>,
}

/// Whether `t` names a data type whose constructor fields hold `div` (`field_div_input`).
/// `in_field`: `t` is (part of) such a field, where any `div` counts.
fn field_div(env: &Env, t: &Ty, in_field: bool, seen: &mut Followed) -> bool {
    match t {
        Ty::Fun(a, e, r) => {
            field_div(env, a, in_field, seen)
                || field_div(env, e, in_field, seen)
                || field_div(env, r, in_field, seen)
        }
        Ty::Row(l, u, _) => {
            (in_field && l.contains(Labels::DIV))
                || u.iter().any(|x| {
                    x.args.iter().any(|a| field_div(env, a, in_field, seen))
                        || env.effect(&x.name).is_some_and(|e| {
                            seen.effects.insert(x.name.clone())
                                && e.ops.iter().any(|op| {
                                    op.params
                                        .iter()
                                        .chain([&op.result])
                                        .any(|p| field_div(env, p, true, seen))
                                })
                        })
                })
        }
        Ty::Con(n, xs) => {
            xs.iter().any(|x| field_div(env, x, in_field, seen))
                || env.data(n).is_some_and(|d| {
                    seen.data.insert(n.clone())
                        && d.ctors.iter().any(|c| {
                            c.fields
                                .iter()
                                .chain(&c.result)
                                .any(|f| field_div(env, f, true, seen))
                        })
                })
        }
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::RowGen(_) => false,
    }
}

/// The types a heap read takes a value out of (`builtins::HEAP_READS`).
const CELLS: &[&str] = &["Ref", "Array", "Chan", "Mutex", "Task"];

/// Whether a function of scheme type `t` may be handed a cell holding a function: through a
/// parameter (at any depth, a callback's own parameters and results included, and through
/// data types' fields) or a label argument on its result spine (an operation's result). A
/// cell in its final result is not followed: it cannot read a cell it has handed back (the
/// caller's own read has `div`).
///
/// A type variable in a cell is a function only for the caller: the definition itself can
/// call a value of that type only by handing it to something that takes one, so it counts
/// when it also occurs where it can be handed on (`applied_gens`), its final result included
/// (the caller may call what it gives back, with no read of its own): `(-> (Array a) (List
/// a))` does not keep the claim. This covers cells a callee reads too; a read in the
/// definition's own body keeps its `div` anyway (`Env::heap_readers`).
pub(crate) fn cell_input(env: &Env, t: &Ty) -> bool {
    let mut applied = BTreeSet::new();
    let mut cur = t;
    while let Ty::Fun(a, e, r) = cur {
        applied_gens(env, a, false, &mut applied);
        applied_gens(env, e, true, &mut applied);
        cur = r;
    }
    applied_gens(env, cur, true, &mut applied);
    let mut seen = Vec::new();
    let mut cur = t;
    while let Ty::Fun(a, e, r) = cur {
        if reaches_cell(env, a, Some(&applied), &mut seen)
            || reaches_cell(env, e, Some(&applied), &mut seen)
        {
            return true;
        }
        cur = r;
    }
    false
}

/// Adds to `out` the scheme variables occurring in `t` where a function holding a value of
/// theirs can pass it on (`given`): a nested function's parameter, an effect label's argument,
/// or the argument of a data type that may hold a function or refine its arguments when
/// matched (a constructor field or a match can hand the value on).
fn applied_gens(env: &Env, t: &Ty, given: bool, out: &mut BTreeSet<u32>) {
    match t {
        Ty::Gen(i) if given => {
            out.insert(*i);
        }
        Ty::Fun(a, e, r) => {
            applied_gens(env, a, true, out);
            applied_gens(env, e, true, out);
            applied_gens(env, r, given, out);
        }
        Ty::Row(_, u, _) => {
            for x in u.iter().flat_map(|u| &u.args) {
                applied_gens(env, x, true, out);
            }
        }
        Ty::Con(n, xs) => {
            let given = given
                || env
                    .data(n)
                    .is_some_and(|d| !d.first_order || d.ctors.iter().any(|c| c.refines()));
            for x in xs {
                applied_gens(env, x, given, out);
            }
        }
        _ => {}
    }
}

/// Whether a value of type `t` can hold a cell whose contents may hold a function, a variable
/// in `applied` (or any variable, when None) counting as one. `seen` holds the data types
/// already followed; past a bound (a type that grows as it recurses), the answer is yes.
fn reaches_cell(
    env: &Env,
    t: &Ty,
    applied: Option<&BTreeSet<u32>>,
    seen: &mut Vec<(Ty, bool)>,
) -> bool {
    match t {
        Ty::Con(n, xs) if CELLS.contains(&n.as_str()) => {
            xs.iter().any(|x| !holds_no_function(env, x, applied))
        }
        Ty::Con(n, xs) => {
            if xs.iter().any(|x| reaches_cell(env, x, applied, seen)) {
                return true;
            }
            let Some(d) = env.data(n) else {
                return false;
            };
            let key = (t.clone(), applied.is_some());
            if seen.contains(&key) {
                return false;
            }
            if seen.len() >= 64 {
                return true;
            }
            seen.push(key);
            let (rows, args): (Vec<_>, Vec<_>) =
                xs.iter().zip(&d.row_params).partition(|(_, row)| **row);
            let args: Vec<Ty> = args.into_iter().map(|(x, _)| x.clone()).collect();
            let rows: Vec<Ty> = rows.into_iter().map(|(x, _)| x.clone()).collect();
            d.ctors.iter().any(|c| {
                // A constructor with variables of its own (an existential or a refinement):
                // its fields are followed as written, where any variable in a cell counts.
                let plain = c.scheme.vars.len() == args.len() && c.result == d.param_vars();
                c.fields.iter().any(|f| {
                    if plain {
                        reaches_cell(env, &subst_scheme(f, &args, &rows), applied, seen)
                    } else {
                        reaches_cell(env, f, None, seen)
                    }
                })
            })
        }
        Ty::Fun(a, e, r) => {
            reaches_cell(env, a, applied, seen)
                || reaches_cell(env, e, applied, seen)
                || reaches_cell(env, r, applied, seen)
        }
        Ty::Row(_, u, _) => u.iter().any(|l| {
            l.args.iter().any(|x| reaches_cell(env, x, applied, seen))
                || ops_reach_cell(env, l, applied, seen)
        }),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::RowGen(_) => false,
    }
}

/// Whether an operation of the user effect `l` takes or returns a value that can hold a cell
/// whose contents may hold a function (`reaches_cell`): a handler can hand the definition
/// such a cell, or fill one the definition hands it.
fn ops_reach_cell(
    env: &Env,
    l: &ULabel,
    applied: Option<&BTreeSet<u32>>,
    seen: &mut Vec<(Ty, bool)>,
) -> bool {
    let Some(e) = env.effect(&l.name) else {
        return false;
    };
    if e.params.len() != l.args.len() {
        return true;
    }
    let key = (
        Ty::Row(Labels::EMPTY, vec![l.clone()], None),
        applied.is_some(),
    );
    if seen.contains(&key) {
        return false;
    }
    if seen.len() >= 64 {
        return true;
    }
    seen.push(key);
    e.ops.iter().any(|op| {
        op.params
            .iter()
            .chain([&op.result])
            .any(|t| reaches_cell(env, &subst_gen(t, &l.args), applied, seen))
    })
}

/// Whether a value of scheme type `t` holds no function, even inside a data type
/// (`Checker::heap_safe` on a scheme's type). A variable may be one, unless `applied` leaves
/// it out.
fn holds_no_function(env: &Env, t: &Ty, applied: Option<&BTreeSet<u32>>) -> bool {
    match t {
        Ty::Gen(i) => applied.is_some_and(|a| !a.contains(i)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Fun(..) => false,
        Ty::Con(n, xs) => {
            (OPAQUE_TYPES.contains(&n.as_str()) || env.data(n).is_none_or(|d| d.first_order))
                && xs.iter().all(|x| holds_no_function(env, x, applied))
        }
        Ty::Row(..) | Ty::RowGen(_) => true,
    }
}

/// For a heap-read built-in (`builtins::HEAP_READS`), the position in its instantiation of the
/// type of the value it reads; None for any other name, or when its scheme lacks the variable.
pub fn heap_read_elem(env: &Env, name: &str) -> Option<usize> {
    let (_, var) = HEAP_READS.iter().find(|(n, _)| *n == name)?;
    env.builtins
        .get(name)?
        .vars
        .iter()
        .position(|v| v.name == *var)
}

/// Whether a value of type `t` read from the heap may be a function, as `Checker::heap_safe`
/// decides it: a type variable may be one.
pub fn may_be_function(env: &Env, t: &Ty) -> bool {
    !holds_no_function(env, t, None)
}

/// Whether calling the built-in `name` at instantiation `inst` reads a value that may be a
/// function out of mutable or shared storage (`builtins::HEAP_READS`), as
/// `Checker::decide_heap_reads` decides it: such a read has `div`.
pub fn reads_function(env: &Env, name: &str, inst: &[Ty]) -> bool {
    if !HEAP_READS.iter().any(|(n, _)| *n == name) {
        return false;
    }
    heap_read_elem(env, name)
        .and_then(|i| inst.get(i))
        .is_none_or(|t| may_be_function(env, t))
}

/// Whether the definition body `core` itself reads a value that may be a function out of
/// mutable or shared storage (`reads_function`), with `zonk` resolving its types. An
/// assumption does not remove that read's `div` (`Env::heap_readers`): the cell may be one
/// the definition holds (a global, or a ref it captured) and its caller filled with a closure
/// that calls the definition (Landin's knot). In `close_group` an element type still
/// unconstrained counts (a variable), though finalizing makes it Unit, which does not: only the
/// batch's own callers keep `div` then, which is safe (such a value is never called).
pub fn core_reads_function(env: &Env, core: &Core, zonk: &dyn Fn(&Ty) -> Ty) -> bool {
    let go = |c: &Core| core_reads_function(env, c, zonk);
    match core {
        Core::Builtin { name, inst } => {
            let inst: Vec<Ty> = inst.iter().map(zonk).collect();
            reads_function(env, name, &inst)
        }
        Core::Lit(_)
        | Core::Local { .. }
        | Core::Global { .. }
        | Core::Op { .. }
        | Core::Hole { .. } => false,
        Core::Ctor { args, .. } => args.iter().any(go),
        Core::App(f, a) => go(f) || go(a),
        Core::Lam { body, .. } | Core::Quote(body) | Core::Splice(body) => go(body),
        Core::Let { value, body, .. } => go(value) || go(body),
        Core::LetRec { binds, body } => binds.iter().any(|b| go(&b.value)) || go(body),
        Core::If(c, t, e) => go(c) || go(t) || go(e),
        Core::Match { scrut, arms, .. } => go(scrut) || arms.iter().any(|a| go(&a.body)),
        Core::Handle {
            body, clauses, ret, ..
        } => go(body) || clauses.iter().any(go) || ret.as_deref().is_some_and(go),
    }
}

/// The names of the user effects on `s`'s result spine: what calling it fully may perform
/// (`main` may perform none, H8).
pub fn user_spine_labels(s: &Scheme) -> Vec<String> {
    spine_user_labels(&s.ty)
        .into_iter()
        .map(|u| u.name)
        .collect()
}

/// What running a property does: evaluating it (`eval`), then applying it to all its inputs,
/// as builtin labels and the user labels on the property's result spine (H8). For a spec's
/// property, `implementation` is the definition under test; its rows flow into the
/// property's through the property's first parameter.
pub fn property_effects(
    env: &Env,
    prop: &Scheme,
    eval: Labels,
    implementation: Option<&Scheme>,
) -> (Labels, Vec<ULabel>) {
    let mut tvs = Tvs::new();
    let (t, _) = tvs.instantiate(prop, 1);
    if let (Some(imp), Ty::Fun(self_ty, _, _)) = (implementation, &t) {
        let (it, _) = tvs.instantiate(imp, 1);
        // A mismatch is reported elsewhere (`spec.type_mismatch`).
        let _ = tvs.unify(env, self_ty, &it);
    }
    let t = tvs.zonk(&t);
    (eval.union(spine_labels(&t)), spine_user_labels(&t))
}

/// Whether a value of type `t` can hold a `Ref` or `Array`.
pub fn holds_mutable(env: &Env, t: &Ty) -> bool {
    Tvs::new().sendable_violation(env, t).is_some()
}
