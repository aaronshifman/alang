//! The definitions and data types a program needs: everything reachable from its entry.

use std::collections::BTreeMap;
use std::collections::btree_map::Entry;

use alang_store::{Codebase, HCore, HData, HDef, HPat, Hash, TermRef, TyRef};
use alang_syntax::Diagnostic;

/// Where lowering loads stored groups from.
pub trait Source {
    fn term_group(&self, hash: &Hash) -> Result<Vec<HDef>, Diagnostic>;
    fn data_group(&self, hash: &Hash) -> Result<Vec<HData>, Diagnostic>;
    /// A definition's current name, or `Name#hash` (for fault reports and debugging).
    fn term_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic>;
}

impl Source for Codebase {
    fn term_group(&self, hash: &Hash) -> Result<Vec<HDef>, Diagnostic> {
        Codebase::term_group(self, hash)
    }

    fn data_group(&self, hash: &Hash) -> Result<Vec<HData>, Diagnostic> {
        Codebase::data_group(self, hash)
    }

    fn term_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic> {
        Codebase::term_name(self, hash, idx)
    }
}

/// A top-level definition the program uses.
#[derive(Debug, Clone)]
pub struct Member {
    pub name: String,
    pub def: HDef,
}

#[derive(Debug, Clone, Default)]
pub struct Collected {
    /// Every reachable definition, by `(group, index)`. Whole groups are loaded.
    pub terms: BTreeMap<(Hash, u32), Member>,
    /// Every data group that a reachable constructor or pattern mentions.
    pub data: BTreeMap<Hash, Vec<HData>>,
}

/// Loads everything `entry` reaches.
pub fn collect(src: &dyn Source, entry: &HDef) -> Result<Collected, Diagnostic> {
    let mut c = Collected::default();
    let ph = alang_store::prelude_hash();
    c.data.insert(ph, src.data_group(&ph)?);
    let mut refs = Refs::default();
    refs.core(&entry.body);
    loop {
        for h in std::mem::take(&mut refs.data) {
            if let Entry::Vacant(e) = c.data.entry(h) {
                e.insert(src.data_group(&h)?);
            }
        }
        let Some(h) = refs.terms.pop() else { break };
        if c.terms.contains_key(&(h, 0)) {
            continue;
        }
        let defs = src.term_group(&h)?;
        for d in &defs {
            refs.core(&d.body);
        }
        for (i, def) in defs.into_iter().enumerate() {
            let name = src.term_name(&h, i as u32)?;
            c.terms.insert((h, i as u32), Member { name, def });
        }
    }
    Ok(c)
}

/// Group hashes found while walking bodies (duplicates are fine).
#[derive(Default)]
struct Refs {
    terms: Vec<Hash>,
    data: Vec<Hash>,
}

impl Refs {
    fn core(&mut self, e: &HCore) {
        match e {
            HCore::Ref {
                target: TermRef::Def { group, .. },
                ..
            } => self.terms.push(*group),
            HCore::Ctor { ty, args, .. } => {
                self.ty(ty);
                for a in args {
                    self.core(a);
                }
            }
            HCore::App(f, a) => {
                self.core(f);
                self.core(a);
            }
            HCore::Lam { body, .. } => self.core(body),
            HCore::Let { value, body, .. } => {
                self.core(value);
                self.core(body);
            }
            HCore::If(a, b, c) => {
                self.core(a);
                self.core(b);
                self.core(c);
            }
            HCore::Match { scrut, arms, .. } => {
                self.core(scrut);
                for (p, b) in arms {
                    self.pat(p);
                    self.core(b);
                }
            }
            HCore::Quote(e) | HCore::Splice(e) => self.core(e),
            HCore::Ref {
                target: TermRef::Local(_),
                ..
            }
            | HCore::Lit(_)
            | HCore::Var { .. }
            | HCore::Builtin { .. } => {}
        }
    }

    fn ty(&mut self, t: &TyRef) {
        if let TyRef::Data { group, .. } = t {
            self.data.push(*group);
        }
    }

    fn pat(&mut self, p: &HPat) {
        if let HPat::Ctor { ty, fields, .. } = p {
            self.ty(ty);
            for f in fields {
                self.pat(f);
            }
        }
    }
}
