//! Effect labels (V3). Rows themselves are `Ty::Row`; this is the label set.

use std::fmt;

use crate::env::Env;
use crate::ty::{Scheme, Tvs, Ty};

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

fn row_labels(e: &Ty) -> Labels {
    match e {
        Ty::Row(l, _) => *l,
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

/// `s` with `div` removed from the rows on its result spine (`assume-total`, plan A11).
pub fn strip_div(s: &Scheme) -> Scheme {
    fn go(t: &Ty) -> Ty {
        match t {
            Ty::Fun(a, e, r) => {
                let e = match &**e {
                    Ty::Row(l, tail) => Ty::Row(l.minus(Labels::DIV), tail.clone()),
                    other => other.clone(),
                };
                Ty::arrow((**a).clone(), e, go(r))
            }
            other => other.clone(),
        }
    }
    Scheme {
        ty: go(&s.ty),
        ..s.clone()
    }
}

/// What running a property does: evaluating it (`eval`), then applying it to all its inputs.
/// For a spec's property, `implementation` is the definition under test; its rows flow into
/// the property's through the property's first parameter.
pub fn property_effects(
    env: &Env,
    prop: &Scheme,
    eval: Labels,
    implementation: Option<&Scheme>,
) -> Labels {
    let mut tvs = Tvs::new();
    let (t, _) = tvs.instantiate(prop, 1);
    if let (Some(imp), Ty::Fun(self_ty, _, _)) = (implementation, &t) {
        let (it, _) = tvs.instantiate(imp, 1);
        // A mismatch is reported elsewhere (`spec.type_mismatch`).
        let _ = tvs.unify(env, self_ty, &it);
    }
    eval.union(spine_labels(&tvs.zonk(&t)))
}

/// Whether a value of type `t` can hold a `Ref` or `Array`.
pub fn holds_mutable(env: &Env, t: &Ty) -> bool {
    Tvs::new().sendable_violation(env, t).is_some()
}
