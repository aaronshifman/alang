//! The callees' interfaces (V6 A6, A9): which of a callee's spec props mono may use as axioms,
//! and whether a property's cached proof, V5's or modular, is valid now.
//!
//! A prop is usable when its proof against the callee is currently valid, and it is not on the
//! ancestor chain (the props whose validity is being decided above this one), so a proof never
//! rests on itself. A V5 row is valid through [`proofcache::plain_valid`]; a modular row is
//! valid when mono, with this provider at the chain one longer, gives the very query it was
//! proved by (its key), which decides the callees' validity in turn, down to [`MAX_DEPTH`].
//! Since V5.1 (item 4) it is also valid when mono, offered only the axioms it was proved with
//! (all still usable), gives that query: proving more of a callee's props keeps it.

use std::collections::HashMap;

use alang_smt::{encode, mono};
use alang_store::{Assumption, Codebase, Hash, Kind, MemberRef, ModularRecord, PropInfo};
use alang_syntax::Diagnostic;

use super::combine::false_failure;
use super::{Proof, ProofStatus, modular_key};
use crate::proofcache::{self, Row, Valid};
use crate::run::Status;

/// A `(prop, implementation)` pair.
pub(crate) type Pair = (MemberRef, Option<MemberRef>);

/// The longest ancestor chain a modular row's validity is decided under (A9): deeper, a row is
/// not valid (conservative: it is proved again).
pub(crate) const MAX_DEPTH: usize = 4;

/// The callees' interfaces for one property's attempt or validity check (A6, A9).
pub(crate) struct Interfaces<'a> {
    cb: &'a Codebase,
    active: &'a [Assumption],
    /// The (prop, impl) pairs whose validity is being decided above this one: never axioms.
    ancestors: Vec<Pair>,
    memo: &'a mut Memo,
}

/// Validity per (prop, impl, ancestors), for one `check`/`cached`/`cached_all` call: dropped
/// whenever the call stores or forgets a proof, or records a `false` failure
/// ([`proofcache::Cache`]). Whether a prop reaches a callee depends on code alone, so it is kept.
#[derive(Default)]
pub(crate) struct Memo {
    valid: HashMap<(MemberRef, Option<MemberRef>, Vec<Pair>), Option<Valid>>,
    /// Per (prop, callee): see [`shape`].
    shapes: HashMap<(MemberRef, MemberRef), Shape>,
}

impl Memo {
    pub(crate) fn clear(&mut self) {
        self.valid.clear();
    }
}

/// Whether `prog`, a prop `q`'s inlined program (V5's, no specs) against `callee`, fills
/// `callee`'s all-`Int` instance with its body: then a valid proof of `q` discharged that
/// body's definedness obligations and recorded its assume-total, so abstracting `callee`
/// loses neither (A6, as refined after the final review). Since V5.1 item 3 those obligations
/// may assume `callee`'s requires rows, so they hold only for calls that meet them: every call
/// of an abstracted callee is checked against its rows (a call obligation,
/// `query::call_obligations`). A prop that ignores its subject never reaches it. A copy
/// specialised for function arguments (V5.1 P-1) is not that body: it does not count.
fn reaches(prog: &mono::Program, callee: MemberRef) -> bool {
    prog.funs.iter().any(|f| {
        // A member lifted from `callee`'s body (LR1) is not its body.
        f.member == callee
            && f.lifted.is_none()
            && !f.opaque
            && f.fns.is_empty()
            && !f.lambda
            && f.inst.iter().all(|t| *t == mono::MTy::Int)
    })
}

/// What `q`'s inlined program (V5's, no specs) against a callee says about using `q` as an
/// axiom of it: whether it [`reaches`] the callee's body, and (V5.1 item 2) whether it has an
/// opaque input, proved only of the values its generate-via builds. Such a prop is no axiom:
/// an axiom holds of every value of its inputs' types, and mono would decline its walk
/// anyway, losing the whole modular program. Both false when mono declines `q`.
#[derive(Debug, Clone, Copy)]
struct Shape {
    reaches: bool,
    via: bool,
}

fn shape(cb: &Codebase, q: &PropInfo, callee: MemberRef) -> Shape {
    match mono::property(cb, q.member, &q.name, Some(callee)) {
        Ok(prog) => Shape {
            reaches: reaches(&prog, callee),
            via: prog.vias.iter().any(Option::is_some),
        },
        Err(_) => Shape {
            reaches: false,
            via: false,
        },
    }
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

    /// Whether `(q, imp)`'s proof is currently valid (A9); a store error counts as not valid.
    pub(crate) fn valid(&mut self, q: &PropInfo, imp: Option<MemberRef>) -> bool {
        matches!(self.validity(q, imp), Ok(Some(_)))
    }

    /// `(q, imp)`'s valid proof (A9), memoised: V5's row if it is valid; otherwise, when `q`
    /// has modular rows and the chain is short enough, the modular row of the query mono gives
    /// now with `q` on the chain, if that query abstracts a callee and its row is valid.
    pub(crate) fn validity(
        &mut self,
        q: &PropInfo,
        imp: Option<MemberRef>,
    ) -> Result<Option<Valid>, Diagnostic> {
        let key = (q.member, imp, self.ancestors.clone());
        if let Some(v) = self.memo.valid.get(&key) {
            return Ok(v.clone());
        }
        let v = match proofcache::plain_valid(self.cb, self.active, q, imp)? {
            Some(proof) => Some(Valid {
                proof,
                row: Row::Plain,
            }),
            None => self.modular_validity(q, imp)?,
        };
        self.memo.valid.insert(key, v.clone());
        Ok(v)
    }

    fn modular_validity(
        &mut self,
        q: &PropInfo,
        imp: Option<MemberRef>,
    ) -> Result<Option<Valid>, Diagnostic> {
        if self.ancestors.len() >= MAX_DEPTH || !self.cb.has_modular_proofs_for(&q.name)? {
            return Ok(None);
        }
        let (cb, active) = (self.cb, self.active);
        let mut chain = self.ancestors.clone();
        chain.push((q.member, imp));
        let mut below = Interfaces::new(cb, active, chain, self.memo);
        // The query mono gives now, with every usable interface: valid when its row is.
        let mut now = None;
        if let Some((prog, key)) = keyed(cb, q, imp, &mut below) {
            now = Some(key);
            if let Some(row) = cb.modular_proof(key)?
                && let Some(v) = valid_row(cb, active, row, prog)
            {
                return Ok(Some(v));
            }
        }
        // V5.1 item 4: a row proved with fewer axioms than the callees have now (a prop proved
        // since). The restricted program is the query the row proved (its key), and each of its
        // axioms is a prop that is valid now: so the query's `unsat` still proves the property.
        // A row from before V5.1 has no axiom set: it is valid for its exact query alone.
        // Rows that can't be valid are skipped before mono (skipping only ever loses a proof).
        let mut tried: Vec<Vec<MemberRef>> = Vec::new();
        for row in cb.modular_proofs_for(&q.name, MONOTONE_ROWS)? {
            if Some(row.key) == now || row.encoding != alang_smt::ENCODING_VERSION {
                continue;
            }
            let Some(allowed) = proofcache::parse_axioms(&row.axioms) else {
                continue;
            };
            if allowed.is_empty() {
                continue;
            }
            // Restricted matches axioms by prop, so two sets of the same props are one query.
            let mut props: Vec<MemberRef> = allowed.iter().map(|(_, p)| *p).collect();
            props.sort();
            props.dedup();
            if tried.contains(&props) {
                continue;
            }
            tried.push(props);
            // A prop recorded against a callee that is still current must still be usable
            // for it (`usable` rests on the memoised validity).
            let unusable = allowed.iter().any(|(c, p)| {
                below.current_name(*c).is_some()
                    && !below
                        .usable(*c)
                        .is_some_and(|us| us.iter().any(|u| u.member == *p))
            });
            if unusable {
                continue;
            }
            let mut restricted = Restricted {
                inner: &mut below,
                allowed: &allowed,
            };
            let Some((prog, key)) = keyed(cb, q, imp, &mut restricted) else {
                continue;
            };
            if key == row.key
                && let Some(v) = valid_row(cb, active, row, prog)
            {
                return Ok(Some(v));
            }
        }
        Ok(None)
    }

    /// Whether `q`'s checks row against `callee` is a `false` failure (A16); a store error
    /// counts as refuted.
    fn refuted(&self, q: &PropInfo, callee: MemberRef) -> bool {
        match self.cb.check_record(q.member, Some(callee)) {
            Ok(r) => r.is_some_and(|r| false_failure(Status::parse(&r.status), r.fault.as_deref())),
            Err(_) => true,
        }
    }

    /// `callee`'s current name (see [`current_name`]).
    fn current_name(&self, callee: MemberRef) -> Option<String> {
        current_name(self.cb, callee)
    }

    /// `callee`'s spec props whose proof against it is valid, minus any on the ancestor chain
    /// and any a concrete input refutes (a `false` failure in its checks row: a proof merged
    /// next to that refutation is not yet forgotten, but is no axiom) and any with an opaque
    /// input (V5.1 item 2, see [`Shape`]), in spec order; `None` when `callee` has no current
    /// name.
    fn usable(&mut self, callee: MemberRef) -> Option<Vec<PropInfo>> {
        let name = self.current_name(callee)?;
        let props = self.cb.spec_props(&name).ok()?;
        let mut usable = Vec::new();
        for q in props {
            let ancestor = self.ancestors.iter().any(|(a, _)| *a == q.member);
            if !ancestor
                && !self.refuted(&q, callee)
                && self.valid(&q, Some(callee))
                && !self.shape(&q, callee).via
            {
                usable.push(q);
            }
        }
        Some(usable)
    }

    /// Whether some prop of `props` (usable props of `callee`) covered its body (see
    /// [`reaches`]): then `callee` may be abstracted with them, the others being true, so they
    /// come along as axioms.
    fn covered(&mut self, callee: MemberRef, props: &[PropInfo]) -> bool {
        props.iter().any(|q| self.shape(q, callee).reaches)
    }

    /// `q`'s [`Shape`] against `callee`, memoised.
    fn shape(&mut self, q: &PropInfo, callee: MemberRef) -> Shape {
        let cb = self.cb;
        *self
            .memo
            .shapes
            .entry((q.member, callee))
            .or_insert_with(|| shape(cb, q, callee))
    }
}

/// How many of a property's newest modular rows its validity rebuilds from their axioms
/// (V5.1 item 4), when the query mono gives now has no valid row. Older rows are not
/// considered (the property is proved again); "newest" is by the image's rowid, which a
/// replaced or merged row renews.
const MONOTONE_ROWS: usize = 8;

/// `q`'s program against `imp` under `specs`, and its modular key, when mono gives one that
/// abstracts some callee.
fn keyed(
    cb: &Codebase,
    q: &PropInfo,
    imp: Option<MemberRef>,
    specs: &mut dyn mono::Specs,
) -> Option<(mono::Program, Hash)> {
    let prog = mono::property_with(cb, q.member, &q.name, imp, specs).ok()?;
    if prog.abstracted.is_empty() {
        return None;
    }
    let key = modular_key(&encode::encode(&prog, encode::Options { sabotage: false }));
    Some((prog, key))
}

/// `row`'s proof, when its assumptions (assume-totals and assumed requires rows) are valid
/// now; `prog` is the program whose key is `row`'s.
fn valid_row(
    cb: &Codebase,
    active: &[Assumption],
    row: ModularRecord,
    prog: mono::Program,
) -> Option<Valid> {
    let assumptions = proofcache::valid_assumptions(cb, row.encoding, &row.assumptions, active)?;
    Some(Valid {
        proof: Proof {
            status: ProofStatus::Proved,
            method: Some(row.method),
            solver: Some(row.solver),
            assumptions,
            reason: None,
            // The query is the row's, so these are the callees it was proved with.
            callees: prog.abstracted.into_iter().map(|(n, _)| n).collect(),
        },
        row: Row::Modular(row.key),
    })
}

impl mono::Specs for Interfaces<'_> {
    /// `callee`'s usable props (see [`Interfaces::usable`]), when one of them reaches `callee`
    /// (see [`reaches`]); otherwise `None`.
    fn interface(&mut self, callee: MemberRef) -> Option<Vec<PropInfo>> {
        let usable = self.usable(callee)?;
        self.covered(callee, &usable).then_some(usable)
    }

    fn requires(&mut self, callee: MemberRef) -> Vec<(String, MemberRef)> {
        requires_of(self.cb, callee)
    }
}

/// The interfaces as `inner` gives them, cut down to the axioms `allowed`: a callee is
/// abstracted only when every allowed prop among its current spec props is still usable, with
/// exactly those props, in `inner`'s order (V5.1 item 4). Mono then gives the query a modular
/// row was proved with, when its axioms are all still proved. Axioms are matched by prop, not
/// by the callee member they were recorded against, so a callee reimplemented since (its props
/// proved again) still gives them; `allowed` only filters, and the key must match. Requires
/// rows are `inner`'s, unchanged (V5.1 item 3): the rows the proof assumed are checked with its
/// assumptions.
struct Restricted<'r, 'a> {
    inner: &'r mut Interfaces<'a>,
    allowed: &'r [(MemberRef, MemberRef)],
}

impl mono::Specs for Restricted<'_, '_> {
    fn interface(&mut self, callee: MemberRef) -> Option<Vec<PropInfo>> {
        let name = self.inner.current_name(callee)?;
        let want: Vec<MemberRef> = self
            .inner
            .cb
            .spec_props(&name)
            .ok()?
            .into_iter()
            .map(|q| q.member)
            .filter(|m| self.allowed.iter().any(|(_, p)| p == m))
            .collect();
        if want.is_empty() {
            return None;
        }
        let kept: Vec<PropInfo> = self
            .inner
            .usable(callee)?
            .into_iter()
            .filter(|q| want.contains(&q.member))
            .collect();
        (kept.len() == want.len() && self.inner.covered(callee, &kept)).then_some(kept)
    }

    fn requires(&mut self, callee: MemberRef) -> Vec<(String, MemberRef)> {
        self.inner.requires(callee)
    }
}

/// `callee`'s current name, when it has one that names `callee` now (not `Name#hash`, and not
/// a name since rebound to another member).
fn current_name(cb: &Codebase, callee: MemberRef) -> Option<String> {
    let name = cb.term_name(&callee.hash, callee.idx).ok()?;
    (cb.current_member(Kind::Term, &name).ok()?? == callee).then_some(name)
}

/// `callee`'s current requires rows (V6 A1), `(row name, member)` in name order, the row
/// name without the callee's (`pos`); none when it has no current name or a store error.
pub(crate) fn requires_of(cb: &Codebase, callee: MemberRef) -> Vec<(String, MemberRef)> {
    match current_name(cb, callee) {
        Some(name) => requires_named(cb, &name),
        None => Vec::new(),
    }
}

/// The requires rows of the spec of `name` (V6 A1), as [`requires_of`] gives them; none on a
/// store error.
pub(crate) fn requires_named(cb: &Codebase, name: &str) -> Vec<(String, MemberRef)> {
    let prefix = format!("{name}/");
    cb.requires(name)
        .unwrap_or_default()
        .into_iter()
        .map(|r| {
            let row = r.name.strip_prefix(&prefix).unwrap_or(&r.name).to_string();
            (row, r.member)
        })
        .collect()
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

    /// A provider that abstracts exactly the callees it is given, with the props it is given,
    /// whether or not they are proved: to build the query a cyclic proof would have used.
    struct Forced(Vec<(MemberRef, PropInfo)>);

    impl Specs for Forced {
        fn interface(&mut self, callee: MemberRef) -> Option<Vec<PropInfo>> {
            let props: Vec<PropInfo> = self
                .0
                .iter()
                .filter(|(c, _)| *c == callee)
                .map(|(_, q)| q.clone())
                .collect();
            (!props.is_empty()).then_some(props)
        }

        fn requires(&mut self, _: MemberRef) -> Vec<(String, MemberRef)> {
            Vec::new()
        }
    }

    /// A modular row for `q` against `imp`, keyed by the query `forced` gives.
    fn forged(cb: &mut Codebase, q: &PropInfo, imp: MemberRef, forced: Forced) -> Hash {
        let mut forced = forced;
        let prog = mono::property_with(cb, q.member, &q.name, Some(imp), &mut forced).unwrap();
        assert_eq!(
            prog.abstracted.len(),
            1,
            "{}: {:?}",
            q.name,
            prog.abstracted
        );
        let key = modular_key(&encode::encode(&prog, encode::Options { sabotage: false }));
        cb.record_modular_proof(&alang_store::ModularRecord {
            key,
            prop_name: q.name.clone(),
            method: "smt".into(),
            solver: "z3 5.4.1".into(),
            encoding: alang_smt::ENCODING_VERSION,
            assumptions: "[]".into(),
            callees: "[]".into(),
            axioms: String::new(),
        })
        .unwrap();
        key
    }

    #[test]
    fn a_cycle_of_modular_rows_never_validates() {
        // f/p's proof would rest on g/q (f calls g), and g/q's on f/p (q calls f): each modular
        // row is forged with the other's prop as its axiom. Neither is valid (A9): deciding f/p
        // puts it on the chain, so g/q's query there has no axiom from f/p, and is not its row.
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(def g (fn (x) (+ x 1)))
(def f (fn (x) (g x)))
(spec f : (-> Int Int) (prop p (fn (x) (eq (f x) (+ x 1)))))
(spec g : (-> Int Int) (prop q (fn (x) (eq (g x) (f x)))))",
        )
        .unwrap();
        let f = cb.current_member(Kind::Term, "f").unwrap().unwrap();
        let g = cb.current_member(Kind::Term, "g").unwrap().unwrap();
        let p = cb.spec_props("f").unwrap().remove(0);
        let q = cb.spec_props("g").unwrap().remove(0);
        let kp = forged(&mut cb, &p, f, Forced(vec![(g, q.clone())]));
        let kq = forged(&mut cb, &q, g, Forced(vec![(f, p.clone())]));
        assert_ne!(kp, kq);
        let mut cache = proofcache::Cache::load(&cb).unwrap();
        assert_eq!(cache.valid(&cb, &p, Some(f)).unwrap(), None);
        assert_eq!(cache.valid(&cb, &q, Some(g)).unwrap(), None);
        // Not vacuous: the forged keys are the real ones. With g/q proved (a V5 row), f/p's
        // modular row is valid, through g/q's axiom.
        proved(&mut cb, q.member, g);
        let mut cache = proofcache::Cache::load(&cb).unwrap();
        let v = cache.valid(&cb, &p, Some(f)).unwrap().unwrap();
        assert_eq!(
            (v.row, v.proof.callees),
            (Row::Modular(kp), vec!["g".to_string()])
        );
        assert_eq!(
            cache.valid(&cb, &q, Some(g)).unwrap().unwrap().row,
            Row::Plain
        );
        // And with f/p proved instead, g/q's is valid, through f/p's.
        cb.forget_proof(q.member, Some(g)).unwrap();
        proved(&mut cb, p.member, f);
        let mut cache = proofcache::Cache::load(&cb).unwrap();
        let v = cache.valid(&cb, &q, Some(g)).unwrap().unwrap();
        assert_eq!(
            (v.row, v.proof.callees),
            (Row::Modular(kq), vec!["f".to_string()])
        );
    }

    #[test]
    fn a_modular_row_deeper_than_the_depth_cap_is_not_valid() {
        // A chain h0 -> h1 -> ... where each hi/ok's modular row rests on h(i+1)/ok, and the
        // last is a V5 row. Deciding h0/ok puts MAX_DEPTH rows on the chain before the V5 one.
        let mut cb = Codebase::open_in_memory().unwrap();
        let n = MAX_DEPTH + 1;
        let mut src = format!("(def h{n} (fn (x) (+ x 0)))\n");
        for i in (0..n).rev() {
            src += &format!("(def h{i} (fn (x) (h{} x)))\n", i + 1);
        }
        for i in 0..=n {
            // Distinct bodies: props with equal bodies are one member, so one prop on the
            // chain would exclude them all.
            src += &format!(
                "(spec h{i} : (-> Int Int) (prop ok (fn (x) (eq (- (h{i} x) {i}) (- x {i})))))\n"
            );
        }
        cb.define(&src).unwrap();
        let h = |cb: &Codebase, i: usize| {
            let m = cb
                .current_member(Kind::Term, &format!("h{i}"))
                .unwrap()
                .unwrap();
            (m, cb.spec_props(&format!("h{i}")).unwrap().remove(0))
        };
        let (last, ok_last) = h(&cb, n);
        proved(&mut cb, ok_last.member, last);
        for i in 0..n {
            let (m, ok) = h(&cb, i);
            let (next, ok_next) = h(&cb, i + 1);
            forged(&mut cb, &ok, m, Forced(vec![(next, ok_next)]));
        }
        // From h1 down, the chain fits: h1/ok is valid. From h0, it is one too deep.
        let mut cache = proofcache::Cache::load(&cb).unwrap();
        let (h1, ok1) = h(&cb, 1);
        assert!(cache.valid(&cb, &ok1, Some(h1)).unwrap().is_some());
        let (h0, ok0) = h(&cb, 0);
        assert_eq!(cache.valid(&cb, &ok0, Some(h0)).unwrap(), None);
    }
}
