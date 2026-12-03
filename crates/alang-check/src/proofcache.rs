//! Cached proofs (A14, A15): a [`ProofRecord`] as a [`Proof`], and whether it still holds;
//! V6 (A9) adds modular proofs, cached by their query.
//!
//! A V5 row is keyed by the property and implementation members, whose hashes cover all the
//! code and data they reach. A modular row is keyed by the hash of its query's text, so it
//! holds while the callees' interfaces still give that exact query, or (V5.1 item 4) while every
//! axiom it used is still usable and those axioms alone give it. Either is valid while its
//! encoding is the current one and every assumption it rests on is still made, non-stale, for
//! the same member, and (V5.1 item 3) every requires row its obligations assumed is still a
//! current row of its callee. Validity needs no solver.

use alang_store::{Assumption, Codebase, Hash, MemberRef, ModularRecord, ProofRecord, PropInfo};
use alang_syntax::Diagnostic;

use crate::prove::{
    Interfaces, Memo, Pair, Proof, ProofStatus, REQUIRES_TAG, assumption_names, modular_key_of,
    requires_of,
};

/// The assumptions `cb` makes now that are not stale: what a cached proof may rest on. Load
/// once per `check`/`cached` call.
pub(crate) fn active(cb: &Codebase) -> Result<Vec<Assumption>, Diagnostic> {
    Ok(cb.assumptions()?.into_iter().filter(|a| !a.stale).collect())
}

/// A proof an attempt found, to store.
pub(crate) struct Proved<'a> {
    /// `smt`, or `induction on xs`.
    pub(crate) method: &'a str,
    pub(crate) solver: &'a str,
    /// The assumptions it rests on, `(name, at)` (A26), and the requires rows it assumed
    /// (V5.1 item 3, tagged `REQUIRES_TAG`).
    pub(crate) assumed: &'a [(String, MemberRef)],
    /// The abstracted callees (V6): empty unless it is modular.
    pub(crate) callees: &'a [String],
    /// The axioms the modular query used, `(callee, prop)` (V5.1 item 4): empty unless it is
    /// modular.
    pub(crate) axioms: &'a [(MemberRef, MemberRef)],
    /// Its plain query's script, whose hash keys a modular proof (A9).
    pub(crate) script: &'a str,
}

/// Which row a valid proof was read from: what forgetting it deletes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Row {
    /// V5's `proofs` row of the (property, implementation) pair.
    Plain,
    /// A `modular_proofs` row (V6 A9), by its query's key.
    Modular(Hash),
}

/// A valid cached proof, and the row it was read from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Valid {
    pub(crate) proof: Proof,
    pub(crate) row: Row,
}

/// One `check`/`cached`/`cached_all` call's view of the proof cache: the assumptions made, and
/// the validity memo (A9), which every proof stored or forgotten through it drops, since a
/// proof's validity may rest on any other.
pub(crate) struct Cache {
    active: Vec<Assumption>,
    memo: Memo,
    /// How many proofs this call has stored or forgotten: a validity decided at another epoch
    /// may be stale.
    epoch: u64,
}

impl Cache {
    pub(crate) fn load(cb: &Codebase) -> Result<Cache, Diagnostic> {
        Ok(Cache {
            active: active(cb)?,
            memo: Memo::default(),
            epoch: 0,
        })
    }

    /// Changes whenever a proof is stored or forgotten through this cache.
    pub(crate) fn epoch(&self) -> u64 {
        self.epoch
    }

    /// A checks row was recorded; `refuted`: it is a `false` failure, which makes that prop no
    /// axiom (`Interfaces::refuted`), so validity decided before it may be stale.
    pub(crate) fn checked(&mut self, refuted: bool) {
        if refuted {
            self.changed();
        }
    }

    fn changed(&mut self) {
        self.memo.clear();
        self.epoch += 1;
    }

    /// The valid proof of `p` against `implementation` (A15, V6 A9), or `None`. The caller
    /// compares its `solver` with a running solver's label, which this never starts. A modular
    /// row's validity runs mono and the encoder: on an [`alang_smt::STACK`]-sized stack.
    pub(crate) fn valid(
        &mut self,
        cb: &Codebase,
        p: &PropInfo,
        implementation: Option<MemberRef>,
    ) -> Result<Option<Valid>, Diagnostic> {
        self.interfaces(cb, Vec::new()).validity(p, implementation)
    }

    /// The callees' interfaces for deciding validity below `ancestors` (A6, A9).
    pub(crate) fn interfaces<'a>(
        &'a mut self,
        cb: &'a Codebase,
        ancestors: Vec<Pair>,
    ) -> Interfaces<'a> {
        Interfaces::new(cb, &self.active, ancestors, &mut self.memo)
    }

    /// Records `proved`, a proof of `p` against `implementation`. A modular proof (`callees`
    /// non-empty) is recorded by the key of its plain query (A9), replacing any row of that key
    /// (so another solver's row gets this solver's label); any other in V5's table.
    pub(crate) fn store(
        &mut self,
        cb: &mut Codebase,
        p: &PropInfo,
        implementation: Option<MemberRef>,
        proved: &Proved<'_>,
    ) -> Result<(), Diagnostic> {
        let Proved {
            method,
            solver,
            assumed,
            callees,
            axioms,
            script,
        } = *proved;
        self.changed();
        if callees.is_empty() {
            return cb.record_proof(&ProofRecord {
                prop: p.member,
                implementation,
                method: method.into(),
                solver: solver.into(),
                encoding: alang_smt::ENCODING_VERSION,
                assumptions: render(assumed),
            });
        }
        cb.record_modular_proof(&ModularRecord {
            key: modular_key_of(script),
            prop_name: p.name.clone(),
            method: method.into(),
            solver: solver.into(),
            encoding: alang_smt::ENCODING_VERSION,
            assumptions: render(assumed),
            callees: serde_json::to_string(callees).expect("strings always serialise"),
            axioms: render_axioms(axioms),
        })
    }

    /// Forgets `row`, a proof of `p` against `implementation`.
    pub(crate) fn forget(
        &mut self,
        cb: &mut Codebase,
        p: &PropInfo,
        implementation: Option<MemberRef>,
        row: Row,
    ) -> Result<(), Diagnostic> {
        self.changed();
        match row {
            Row::Plain => cb.forget_proof(p.member, implementation),
            Row::Modular(key) => cb.forget_modular_proof(key),
        }
    }
}

/// The valid V5 proof of `p` against `implementation` (A15), or `None`.
pub(crate) fn plain_valid(
    cb: &Codebase,
    active: &[Assumption],
    p: &PropInfo,
    implementation: Option<MemberRef>,
) -> Result<Option<Proof>, Diagnostic> {
    let Some(row) = cb.proof_record(p.member, implementation)? else {
        return Ok(None);
    };
    Ok(
        valid_assumptions(cb, row.encoding, &row.assumptions, active).map(|assumptions| Proof {
            status: ProofStatus::Proved,
            method: Some(row.method),
            solver: Some(row.solver),
            assumptions,
            reason: None,
            callees: Vec::new(),
        }),
    )
}

/// The display names of a row's assumptions, when the row (made under `encoding`, resting on
/// `assumptions` as [`render`] wrote them) is valid now (A15): `None` when it is not. A
/// requires row it assumed (V5.1 item 3) must still be a current row of its callee in `cb`.
pub(crate) fn valid_assumptions(
    cb: &Codebase,
    encoding: u32,
    assumptions: &str,
    active: &[Assumption],
) -> Option<Vec<String>> {
    if encoding != alang_smt::ENCODING_VERSION {
        return None;
    }
    let assumed = parse(assumptions)?;
    assumed
        .iter()
        .all(|(n, at)| match n.strip_prefix(REQUIRES_TAG) {
            Some(row) => current_row(cb, row, *at),
            None => active.iter().any(|a| a.name == *n && a.at == *at),
        })
        .then(|| assumption_names(assumed.iter().map(|(n, _)| n.as_str())))
}

/// V5.1 item 3: whether a tagged entry's `HASH.IDX CALLEE/ROW` (after the tag) is still a
/// requires row `ROW` of callee member `HASH.IDX`, as member `at`. The callee is found by its
/// member, not its name, which another member may have taken since. An entry in any other
/// shape is not current.
fn current_row(cb: &Codebase, entry: &str, at: MemberRef) -> bool {
    let Some((callee, row)) = entry.split_once(' ') else {
        return false;
    };
    let Some((hash, idx)) = callee.split_once('.') else {
        return false;
    };
    let (Some(hash), Ok(idx)) = (Hash::from_hex(hash), idx.parse()) else {
        return false;
    };
    let Some((_, name)) = row.rsplit_once('/') else {
        return false;
    };
    requires_of(cb, MemberRef { hash, idx })
        .iter()
        .any(|(r, m)| r == name && *m == at)
}

/// `[["name","<hash hex>",idx],…]` (A14).
fn render(assumed: &[(String, MemberRef)]) -> String {
    let rows: Vec<(&str, String, u32)> = assumed
        .iter()
        .map(|(n, at)| (n.as_str(), at.hash.to_string(), at.idx))
        .collect();
    // Never a fallback such as `[]`: that would store a conditional proof as unconditional.
    serde_json::to_string(&rows).expect("strings and integers always serialise")
}

/// The assumptions [`render`] wrote, or `None` for a row it did not write.
fn parse(s: &str) -> Option<Vec<(String, MemberRef)>> {
    let rows: Vec<(String, String, u32)> = serde_json::from_str(s).ok()?;
    rows.into_iter()
        .map(|(n, h, idx)| {
            Some((
                n,
                MemberRef {
                    hash: Hash::from_hex(&h)?,
                    idx,
                },
            ))
        })
        .collect()
}

/// `[["<callee hex>",idx,"<prop hex>",idx],…]`, sorted and without duplicates (V5.1 item 4).
fn render_axioms(axioms: &[(MemberRef, MemberRef)]) -> String {
    let mut rows: Vec<(String, u32, String, u32)> = axioms
        .iter()
        .map(|(c, p)| (c.hash.to_string(), c.idx, p.hash.to_string(), p.idx))
        .collect();
    rows.sort();
    rows.dedup();
    serde_json::to_string(&rows).expect("strings and integers always serialise")
}

/// The axioms [`render_axioms`] wrote, or `None` for a row it did not write (`''` on a row
/// from before V5.1).
pub(crate) fn parse_axioms(s: &str) -> Option<Vec<(MemberRef, MemberRef)>> {
    let rows: Vec<(String, u32, String, u32)> = serde_json::from_str(s).ok()?;
    rows.into_iter()
        .map(|(c, ci, p, pi)| {
            Some((
                MemberRef {
                    hash: Hash::from_hex(&c)?,
                    idx: ci,
                },
                MemberRef {
                    hash: Hash::from_hex(&p)?,
                    idx: pi,
                },
            ))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prove::requires_named;
    use alang_store::Kind;

    #[test]
    fn axioms_round_trip_sorted_and_junk_is_not_trusted() {
        let m = |b: u8, idx: u32| MemberRef {
            hash: Hash([b; 32]),
            idx,
        };
        let a = vec![(m(2, 0), m(5, 1)), (m(1, 3), m(4, 0)), (m(2, 0), m(5, 1))];
        assert_eq!(
            parse_axioms(&render_axioms(&a)),
            Some(vec![(m(1, 3), m(4, 0)), (m(2, 0), m(5, 1))])
        );
        assert_eq!(parse_axioms(&render_axioms(&[])), Some(Vec::new()));
        let h = Hash([1; 32]).to_string();
        for junk in [
            "".to_string(),
            "{}".into(),
            r#"[["zz",0,"zz",0]]"#.into(),
            format!(r#"[["{h}",0]]"#),
            format!(r#"[["{h}",0,"{h}","x"]]"#),
        ] {
            assert_eq!(parse_axioms(&junk), None, "{junk}");
        }
    }

    #[test]
    fn assumptions_round_trip_and_junk_is_not_trusted() {
        let at = MemberRef {
            hash: Hash([7; 32]),
            idx: 2,
        };
        let a = vec![("gcd".to_string(), at)];
        assert_eq!(parse(&render(&a)), Some(a));
        assert_eq!(parse(&render(&[])), Some(Vec::new()));
        assert_eq!(parse("[]"), Some(Vec::new()));
        for junk in ["", "{}", r#"[["gcd","zz",0]]"#, r#"[["gcd"]]"#] {
            assert_eq!(parse(junk), None, "{junk}");
        }
    }

    #[test]
    fn an_assumed_row_is_stored_but_never_shown() {
        // V5.1 item 3: a requires row a proof assumed rides along with its assumptions.
        let at = MemberRef {
            hash: Hash([7; 32]),
            idx: 0,
        };
        let a = vec![
            ("gcd".to_string(), at),
            (format!("{REQUIRES_TAG}{}.0 per/nonzero", at.hash), at),
        ];
        let back = parse(&render(&a)).unwrap();
        assert_eq!(back, a);
        assert_eq!(
            assumption_names(back.iter().map(|(n, _)| n.as_str())),
            ["gcd"]
        );
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(
            "(def per (fn (n) (/ 100 n)))
(spec per : (-> Int Int) (requires nonzero (fn (n) (not (eq n 0)))))",
        )
        .unwrap();
        let per = cb.current_member(Kind::Term, "per").unwrap().unwrap();
        let (_, row) = requires_named(&cb, "per").remove(0);
        let entry = |m: MemberRef, r: &str| format!("{}.{} {r}", m.hash, m.idx);
        assert!(current_row(&cb, &entry(per, "per/nonzero"), row));
        assert!(!current_row(&cb, &entry(per, "per/nonzero"), at));
        assert!(!current_row(&cb, &entry(per, "per/other"), row));
        assert!(!current_row(&cb, &entry(at, "per/nonzero"), row));
        let no_idx = format!("{}.x per/nonzero", per.hash);
        let no_slash = format!("{}.{} nonzero", per.hash, per.idx);
        for junk in [
            "per/nonzero",
            "zz.0 per/nonzero",
            "nonzero",
            &no_idx,
            &no_slash,
        ] {
            assert!(!current_row(&cb, junk, row), "{junk}");
        }
        // `per` renamed `old`, a new `per` with the very same row (the same member), then the
        // row dropped from `old`: an entry about `old` is not current, whatever its name says.
        cb.rename(Kind::Term, "per", "old").unwrap();
        cb.define(
            "(def per (fn (n) (/ 200 n)))
(spec per : (-> Int Int) (requires nonzero (fn (n) (not (eq n 0)))))",
        )
        .unwrap();
        assert_eq!(requires_named(&cb, "per"), [("nonzero".to_string(), row)]);
        assert!(current_row(&cb, &entry(per, "per/nonzero"), row));
        cb.update("old", "(spec old : (-> Int Int) (prop any (fn (n) true)))")
            .unwrap_or_else(|d| panic!("{d:?}"));
        assert_eq!(cb.current_member(Kind::Term, "old").unwrap(), Some(per));
        assert!(!current_row(&cb, &entry(per, "per/nonzero"), row));
    }
}
