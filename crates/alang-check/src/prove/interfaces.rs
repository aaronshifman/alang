//! The callees' interfaces (V6 A6, A9): which of a callee's spec props mono may use as axioms,
//! for one property's attempt.
//!
//! A prop is usable when its proof against the callee is currently valid, and it is not on the
//! ancestor chain (the props whose validity is being decided above this one), so a proof never
//! rests on itself. In Task 3 a proof is valid only through V5's `proofs` row; Task 4 adds
//! modular rows, whose validity runs mono with this provider again at a longer chain.

use std::collections::HashMap;

use alang_smt::mono;
use alang_store::{Assumption, Codebase, Kind, MemberRef, PropInfo};

use crate::proofcache;

/// A `(prop, implementation)` pair.
pub(crate) type Pair = (MemberRef, Option<MemberRef>);

/// The callees' interfaces for one property's attempt or validity check (A6, A9).
pub(crate) struct Interfaces<'a> {
    cb: &'a Codebase,
    active: &'a [Assumption],
    /// The (prop, impl) pairs whose validity is being decided above this one: never axioms.
    ancestors: Vec<Pair>,
    memo: &'a mut Memo,
}

/// Validity per (prop, impl, ancestors).
#[derive(Default)]
pub(crate) struct Memo {
    valid: HashMap<(MemberRef, Option<MemberRef>, Vec<Pair>), bool>,
}

impl<'a> Interfaces<'a> {
    pub(crate) fn new(
        cb: &'a Codebase,
        active: &'a [Assumption],
        ancestors: Vec<Pair>,
        memo: &'a mut Memo,
    ) -> Self {
        Interfaces {
            cb,
            active,
            ancestors,
            memo,
        }
    }

    /// Whether `(q, imp)`'s proof is currently valid (A9). In Task 3, V5's `proofs` row only
    /// ([`proofcache::valid`]); a store error counts as not valid.
    pub(crate) fn valid(&mut self, q: &PropInfo, imp: Option<MemberRef>) -> bool {
        let key = (q.member, imp, self.ancestors.clone());
        if let Some(v) = self.memo.valid.get(&key) {
            return *v;
        }
        let v = matches!(proofcache::valid(self.cb, self.active, q, imp), Ok(Some(_)));
        self.memo.valid.insert(key, v);
        v
    }

    /// `callee`'s current name, when it has one that names `callee` now (not `Name#hash`, and
    /// not a name since rebound to another member).
    fn current_name(&self, callee: MemberRef) -> Option<String> {
        let name = self.cb.term_name(&callee.hash, callee.idx).ok()?;
        (self.cb.current_member(Kind::Term, &name).ok()?? == callee).then_some(name)
    }
}

impl mono::Specs for Interfaces<'_> {
    /// `callee`'s spec props whose proof against it is valid, minus any on the ancestor chain;
    /// `None` when none are left, or `callee` has no current name.
    fn interface(&mut self, callee: MemberRef) -> Option<Vec<PropInfo>> {
        let name = self.current_name(callee)?;
        let props = self.cb.spec_props(&name).ok()?;
        let mut usable = Vec::new();
        for q in props {
            let ancestor = self.ancestors.iter().any(|(a, _)| *a == q.member);
            if !ancestor && self.valid(&q, Some(callee)) {
                usable.push(q);
            }
        }
        (!usable.is_empty()).then_some(usable)
    }

    fn requires(&mut self, callee: MemberRef) -> Vec<(String, MemberRef)> {
        let Some(name) = self.current_name(callee) else {
            return Vec::new();
        };
        let rows = self.cb.requires(&name).unwrap_or_default();
        rows.into_iter()
            .map(|r| {
                let row = r
                    .name
                    .strip_prefix(&format!("{name}/"))
                    .unwrap_or(&r.name)
                    .to_string();
                (row, r.member)
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alang_smt::mono::Specs;
    use alang_store::ProofRecord;

    /// A V5 proof row of `prop` against `imp`, as if proved.
    fn proved(cb: &mut Codebase, prop: MemberRef, imp: MemberRef) {
        cb.record_proof(&ProofRecord {
            prop,
            implementation: Some(imp),
            method: "smt".into(),
            solver: "z3 5.4.1".into(),
            encoding: alang_smt::ENCODING_VERSION,
            assumptions: "[]".into(),
        })
        .unwrap();
    }

    #[test]
    fn a_member_whose_name_is_bound_to_another_has_no_interface() {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(def f (fn (x) (+ x 1)))\n(spec f : (-> Int Int) (prop up (fn (x) (> (f x) x))))",
        )
        .unwrap();
        let old = cb.current_member(Kind::Term, "f").unwrap().unwrap();
        let up = cb.spec_props("f").unwrap().remove(0);
        proved(&mut cb, up.member, old);
        cb.update("f", "(def f (fn (x) (+ x 2)))").unwrap();
        let new = cb.current_member(Kind::Term, "f").unwrap().unwrap();
        assert_ne!(old, new);
        let up = cb.spec_props("f").unwrap().remove(0);
        // The old member's proof row is still there, and valid for it.
        proved(&mut cb, up.member, old);
        let active = proofcache::active(&cb).unwrap();
        let mut memo = Memo::default();
        let mut ifs = Interfaces::new(&cb, &active, Vec::new(), &mut memo);
        assert!(ifs.valid(&up, Some(old)));
        // `f` now names `new`: the old member is never abstracted through `f`'s spec.
        assert_eq!(ifs.interface(old), None);
        // `new` has no proof yet; once proved, it has its interface.
        assert_eq!(ifs.interface(new), None);
        drop(ifs);
        proved(&mut cb, up.member, new);
        let mut memo = Memo::default();
        let mut ifs = Interfaces::new(&cb, &active, Vec::new(), &mut memo);
        assert_eq!(ifs.interface(new), Some(vec![up.clone()]));
        // Nor is a prop on the ancestor chain.
        let mut memo = Memo::default();
        let mut ifs = Interfaces::new(&cb, &active, vec![(up.member, Some(new))], &mut memo);
        assert_eq!(ifs.interface(new), None);
    }
}
