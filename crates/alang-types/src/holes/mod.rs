//! Typed holes (TH1): what the checker records at each hole, and the report built from it once
//! the definition's types are final.

mod candidates;

use std::collections::{HashMap, HashSet};

use alang_syntax::AstPath;

use crate::core::LocalId;
use crate::infer::Checker;
use crate::print::{Namer, type_text};
use crate::ty::{Scheme, Ty};
use candidates::candidates;

/// One hole occurrence, as the checker met it.
#[derive(Debug)]
pub(crate) struct HoleSite {
    pub def: String,
    /// `def` has no annotation: its type was being inferred at the hole, so it is no fill.
    pub def_inferred: bool,
    pub name: Option<String>,
    pub index: u32,
    pub path: AstPath,
    pub ty: Ty,
    /// The context row at the hole: what code there may do.
    pub eff: Ty,
    /// The locals in scope at this stage, innermost first, one per name, with their schemes as
    /// they were at the hole.
    pub locals: Vec<(String, Scheme)>,
    /// Each of `locals`' binding, in the same order: a named hole's fill may use only the
    /// bindings in scope at every occurrence.
    pub local_ids: Vec<LocalId>,
    /// Those of `locals` bound by a `letrec` whose values the hole is in: a fill calling one
    /// recurses.
    pub rec_locals: HashSet<String>,
}

/// What a hole needs (TH1 spec §2), one per hole (a named hole's occurrences share one).
#[derive(Debug, Clone, PartialEq)]
pub struct HoleReport {
    pub name: Option<String>,
    /// Its number: the first occurrence's.
    pub index: u32,
    /// Every occurrence's path, in number order.
    pub paths: Vec<String>,
    /// The expected type, printed; variables free at the end are named like a scheme's.
    pub expected: String,
    /// The effect row available at the (first) hole, printed.
    pub effects: String,
    /// Locals in scope at the first occurrence, innermost first: (name, printed type).
    pub locals: Vec<(String, String)>,
    /// Up to 5 fills, best first (Task 3).
    pub candidates: Vec<Candidate>,
}

/// A fill that type-checks at the hole: `head` alone, or `head` applied to locals.
#[derive(Debug, Clone, PartialEq)]
pub struct Candidate {
    pub head: CandidateHead,
    pub args: Vec<String>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum CandidateHead {
    Local(String),
    /// A global, by its full name (the store shortens it for display).
    Global(String),
    Builtin(String),
}

impl HoleReport {
    /// `?acc` or `?3`.
    pub fn label(&self) -> String {
        label(self.name.as_deref(), self.index)
    }
}

impl HoleSite {
    /// `?acc` or `?3`.
    pub fn label(&self) -> String {
        label(self.name.as_deref(), self.index)
    }
}

fn label(name: Option<&str>, index: u32) -> String {
    match name {
        Some(n) => format!("?{n}"),
        None => format!("?{index}"),
    }
}

/// The reports for `def`'s holes, from the checker's live types (before they are finalized
/// away).
pub(crate) fn reports(ck: &Checker, def: &str) -> Vec<HoleReport> {
    let mut by_hole: Vec<(Option<String>, Vec<&HoleSite>)> = Vec::new();
    let mut named: HashMap<&str, usize> = HashMap::new();
    for s in ck.holes.iter().filter(|s| s.def == def) {
        match &s.name {
            Some(n) => match named.get(n.as_str()) {
                Some(&i) => by_hole[i].1.push(s),
                None => {
                    named.insert(n, by_hole.len());
                    by_hole.push((Some(n.clone()), vec![s]));
                }
            },
            None => by_hole.push((None, vec![s])),
        }
    }
    let mut out: Vec<HoleReport> = by_hole
        .into_iter()
        .map(|(name, mut sites)| {
            sites.sort_by_key(|s| s.index);
            let first = sites[0];
            // One namer per hole, so the locals, the expected type and the effects share names.
            // The locals are named first, so `(fn (x) ?)` reads `x : a`, hole `b`.
            let mut namer = Namer::new();
            // The user's skolems keep their names: claim them before any variable is named.
            let schemes = first.locals.iter().map(|(_, s)| &s.ty);
            let tys: Vec<&Ty> = schemes.chain([&first.ty, &first.eff]).collect();
            ck.tvs.claim_skolems(&tys, &mut namer);
            let locals = first
                .locals
                .iter()
                .map(|(n, s)| {
                    // A generalized local prints with its `forall`.
                    (n.clone(), type_text(&ck.tvs.scheme_surface(s, &mut namer)))
                })
                .collect();
            let expected = type_text(&ck.tvs.to_surface(&first.ty, &mut namer));
            let effects = ck.tvs.row_text(&first.eff, &mut namer);
            HoleReport {
                name,
                index: first.index,
                paths: sites.iter().map(|s| s.path.to_string()).collect(),
                expected,
                effects,
                locals,
                candidates: candidates(ck, &sites),
            }
        })
        .collect();
    out.sort_by_key(|r| r.index);
    out
}
