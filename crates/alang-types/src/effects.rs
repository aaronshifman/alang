//! Effect labels (V3). Rows themselves are `Ty::Row`; this is the label set.

use std::fmt;

use crate::env::Env;
use crate::ty::{Scheme, Tvs, Ty, ULabel, merge_labels};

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
/// under a type constructor (whose parameters' variance is not followed here), or in an
/// effect label's arguments anywhere (they flow both ways).
pub fn strip_div(s: &Scheme) -> Scheme {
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
    // them cannot (see above).
    fn inputs(t: &Ty, input: bool) -> Option<Ty> {
        Some(match t {
            Ty::Fun(a, e, r) => {
                let e = match &**e {
                    Ty::Row(l, _, None) if input && l.contains(Labels::DIV) => return None,
                    e if input => without_div(e),
                    e => e.clone(),
                };
                Ty::arrow(inputs(a, !input)?, e, inputs(r, input)?)
            }
            Ty::Con(..) if input && has_div(t) => return None,
            other => other.clone(),
        })
    }
    fn go(t: &Ty) -> Option<Ty> {
        match t {
            Ty::Fun(a, e, r) => Some(Ty::arrow(inputs(a, true)?, without_div(e), go(r)?)),
            other => Some(other.clone()),
        }
    }
    fn label_div(t: &Ty) -> bool {
        match t {
            Ty::Fun(a, e, r) => label_div(a) || label_div(e) || label_div(r),
            Ty::Con(_, args) => args.iter().any(label_div),
            Ty::Row(_, u, _) => u.iter().any(|x| x.args.iter().any(has_div)),
            _ => false,
        }
    }
    if label_div(&s.ty) {
        return s.clone();
    }
    match go(&s.ty) {
        Some(ty) => Scheme { ty, ..s.clone() },
        None => s.clone(),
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
