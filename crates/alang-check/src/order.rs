//! The order a `check` with `prove` attempts its properties in (V6, after the final review):
//! callees first. A caller's modular proof is keyed by its callees' proved props (A9), so a
//! caller attempted before a callee's props are proved in the same pass gets a key that is
//! stale by the end of it. Targets go in the order of the term-dependency graph among them
//! (ties, and the members of a cycle, by name), then laws, which no target calls. A target's
//! edges are those of its definition and of its spec's props: its props are its callers'
//! axioms, and what they call is abstracted there in turn (A10).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use alang_store::{Codebase, Kind, MemberRef, PropInfo};
use alang_syntax::Diagnostic;

/// The indices of `props` in callee-first order; within one target, and among laws, the given
/// order is kept. Public (hidden) for the std proving report, which checks one owner at a time.
#[doc(hidden)]
pub fn callee_first(cb: &Codebase, props: &[PropInfo]) -> Result<Vec<usize>, Diagnostic> {
    let mut targets: BTreeMap<&str, Option<MemberRef>> = BTreeMap::new();
    for p in props {
        if let Some(t) = p.target.as_deref()
            && !targets.contains_key(t)
        {
            targets.insert(t, cb.current_member(Kind::Term, t)?);
        }
    }
    let mut named: HashMap<MemberRef, Vec<&str>> = HashMap::new();
    for (t, m) in &targets {
        if let Some(m) = m {
            named.entry(*m).or_default().push(t);
        }
    }
    // The other targets each target reaches, through any definitions.
    let mut refs: HashMap<MemberRef, Vec<MemberRef>> = HashMap::new();
    let mut uses: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (t, m) in &targets {
        let mut reached = BTreeSet::new();
        let starts: Vec<MemberRef> = m
            .iter()
            .copied()
            .chain(cb.spec_props(t)?.into_iter().map(|q| q.member))
            .collect();
        {
            let mut seen: HashSet<MemberRef> = starts.iter().copied().collect();
            let mut todo = starts;
            while let Some(at) = todo.pop() {
                if let std::collections::hash_map::Entry::Vacant(e) = refs.entry(at) {
                    e.insert(cb.member_refs(at)?);
                }
                for next in &refs[&at] {
                    if let Some(ts) = named.get(next) {
                        reached.extend(ts.iter().copied().filter(|u| u != t));
                    }
                    if seen.insert(*next) {
                        todo.push(*next);
                    }
                }
            }
        }
        uses.insert(t, reached);
    }
    // Kahn's algorithm, smallest name first; a cycle is broken at its smallest name.
    let mut left: BTreeSet<&str> = targets.keys().copied().collect();
    let mut order: Vec<&str> = Vec::new();
    while !left.is_empty() {
        let next = left
            .iter()
            .copied()
            .find(|t| uses[t].iter().all(|u| !left.contains(u)))
            .unwrap_or_else(|| *left.first().expect("not empty"));
        left.remove(next);
        order.push(next);
    }
    let mut out = Vec::with_capacity(props.len());
    for t in order {
        out.extend((0..props.len()).filter(|&i| props[i].target.as_deref() == Some(t)));
    }
    out.extend((0..props.len()).filter(|&i| props[i].target.is_none()));
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn order(src: &str) -> Vec<String> {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(src).unwrap();
        let props = cb.props().unwrap();
        callee_first(&cb, &props)
            .unwrap()
            .into_iter()
            .map(|i| props[i].name.clone())
            .collect()
    }

    #[test]
    fn callees_come_first_then_names_then_laws() {
        let got = order(
            "(def z (fn (x) (+ x 1)))
(def helper (fn (x) (z x)))
(def a (fn (x) (helper x)))
(def m (fn (x) (- x 1)))
(spec a : (-> Int Int) (prop p (fn (x) (eq (a x) (+ x 1)))) (prop q (fn (x) (> (a x) x))))
(spec m : (-> Int Int) (prop p (fn (x) (< (m x) x))))
(spec z : (-> Int Int) (prop p (fn (x) (> (z x) x))))
(law early (fn (x) (eq (a x) (z x))))",
        );
        // a reaches z through helper (not a target); m is independent, so by name.
        assert_eq!(got, ["m/p", "z/p", "a/p", "a/q", "early"]);
    }

    #[test]
    fn a_cycle_is_broken_by_name() {
        let got = order(
            "(data N (Z) (S N))
(def od (fn (n) (match n ((Z) false) ((S k) (ev k)))))
(def ev (fn (n) (match n ((Z) true) ((S k) (od k)))))
(spec od : (-> N Bool) (prop z (fn (u) (not (od (Z))))))
(spec ev : (-> N Bool) (prop z (fn (u) (ev (Z)))))",
        );
        assert_eq!(got, ["ev/z", "od/z"]);
    }

    #[test]
    fn what_a_targets_props_call_comes_first_too() {
        // a's code never calls b, but its prop does: b's props are axioms inside a's (A10).
        let got = order(
            "(def a (fn (x) (+ x 1)))
(def b (fn (x) (+ x 2)))
(spec a : (-> Int Int) (prop below (fn (x) (< (a x) (b x)))))
(spec b : (-> Int Int) (prop up (fn (x) (> (b x) x))))",
        );
        assert_eq!(got, ["b/up", "a/below"]);
    }
}
