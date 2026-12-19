//! Element-class specialisation (P4 spec §4.2): which scheme variables of each member decide
//! the element class of an array prim it reaches.
//!
//! Over- or under-approximating `relevant` only changes which clones exist, never soundness:
//! a clone's array sites get their classes from `Elem::class` on the clone's real
//! instantiation, which the type checker fixed.

use std::collections::{BTreeMap, BTreeSet};

use alang_store::{HCore, HTy, Hash, TermRef};

use crate::collect::Collected;
use crate::ir::Prim;
use crate::lower::lambdas;

/// Per member, the indices of its scheme variables that decide an array site's class.
pub(crate) type Relevant = BTreeMap<(Hash, u32), BTreeSet<u32>>;

/// The number of a member's scheme variables (`Gen(0..n)` in its body). `first_order` has
/// one entry per scheme variable (alang-store `convert.rs` builds it from the scheme's vars),
/// so its length is that count; local generalised parameters are not in it.
pub(crate) fn scheme_vars(c: &Collected, m: (Hash, u32)) -> u32 {
    c.terms
        .get(&m)
        .map_or(0, |t| t.def.scheme.first_order.len() as u32)
}

/// `relevant(D)` for every collected member `D`, a least fixpoint: `i ∈ relevant(D)` if `D`'s
/// body (its local lambdas included) has a direct `array-get`/`array-set!` at `Gen(i)`, or a
/// direct saturated call of a member `E` instantiating some `k ∈ relevant(E)` at `Gen(i)`.
pub(crate) fn relevant(c: &Collected) -> Relevant {
    let mut rel: Relevant = c.terms.keys().map(|m| (*m, BTreeSet::new())).collect();
    loop {
        let mut changed = false;
        for (&(h, i), m) in &c.terms {
            let n = scheme_vars(c, (h, i));
            let mut found = BTreeSet::new();
            for e in m.def.body.preorder() {
                let HCore::App(..) = e else { continue };
                // Each application node is read as the spine it ends: an inner node of a
                // longer spine has the same head and fewer arguments, so it adds nothing new.
                let mut head = e;
                let mut nargs = 0;
                while let HCore::App(f, _) = head {
                    nargs += 1;
                    head = f;
                }
                let scheme_gen = |t: Option<&HTy>| match t {
                    Some(HTy::Gen(g)) if *g < n => Some(*g),
                    _ => None,
                };
                match head {
                    HCore::Builtin { name, inst } => {
                        let saturated = Prim::of(name).is_some_and(|p| {
                            matches!(p, Prim::ArrayGet | Prim::ArraySet) && nargs >= p.arity()
                        });
                        if saturated && let Some(g) = scheme_gen(inst.first()) {
                            found.insert(g);
                        }
                    }
                    HCore::Ref { target, inst } => {
                        let t = match target {
                            TermRef::Def { group, index } => (*group, *index),
                            TermRef::Local(j) => (h, *j),
                        };
                        let Some(tm) = c.terms.get(&t) else { continue };
                        // Only a direct saturated call of a function is specialised (a CAF never).
                        let arity = lambdas(&tm.def.body);
                        if arity == 0 || nargs < arity {
                            continue;
                        }
                        for k in &rel[&t] {
                            if let Some(g) = scheme_gen(inst.get(*k as usize)) {
                                found.insert(g);
                            }
                        }
                    }
                    _ => {}
                }
            }
            let mine = rel.get_mut(&(h, i)).expect("every member has an entry");
            for g in found {
                changed |= mine.insert(g);
            }
        }
        if !changed {
            return rel;
        }
    }
}
