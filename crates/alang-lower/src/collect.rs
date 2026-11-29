//! The definitions and data types a program needs: everything reachable from its entry.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use alang_store::{Codebase, HCore, HData, HDef, HPat, Hash, TermRef, TyRef};
use alang_syntax::Diagnostic;

/// Where lowering loads stored groups from.
pub trait Source {
    fn term_group(&self, hash: &Hash) -> Result<Vec<HDef>, Diagnostic>;
    fn data_group(&self, hash: &Hash) -> Result<Vec<HData>, Diagnostic>;
    /// A definition's current name, or `Name#hash` (for fault reports and debugging).
    fn term_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic>;
    /// A data type's current name, or `Name#hash`.
    fn data_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic>;
    /// A user effect's current name (or `Name#hash`), and each operation's name and argument
    /// count, in operation order.
    fn effect(&self, hash: &Hash) -> Result<(String, Vec<(String, u32)>), Diagnostic>;
    /// The member a current definition name is bound to, if any: how a data type's via
    /// functions, which its hash names only by name, are found (A1.2).
    fn term_member(&self, name: &str) -> Result<Option<(Hash, u32)>, Diagnostic>;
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

    fn data_name(&self, hash: &Hash, idx: u32) -> Result<String, Diagnostic> {
        Codebase::data_name(self, hash, idx)
    }

    fn effect(&self, hash: &Hash) -> Result<(String, Vec<(String, u32)>), Diagnostic> {
        Codebase::effect_ops(self, hash)
    }

    fn term_member(&self, name: &str) -> Result<Option<(Hash, u32)>, Diagnostic> {
        Ok(self
            .current_member(alang_store::Kind::Term, name)?
            .map(|m| (m.hash, m.idx)))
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
    /// The name of each type in `data` (current, or `Name#hash`), as the environment has it.
    pub data_names: BTreeMap<(Hash, u32), String>,
    /// Members whose body was replaced by their splice's expansion (their origins all point at
    /// the splice).
    pub expanded: BTreeSet<(Hash, u32)>,
    /// Every user effect a reachable operation or `handle` names: its name, and each
    /// operation's name and argument count (V7).
    pub effects: BTreeMap<Hash, (String, Vec<(String, u32)>)>,
}

impl Collected {
    /// Loads the data group `h` and the names of its types, unless it is already here.
    pub fn add_data(&mut self, src: &dyn Source, h: Hash) -> Result<(), Diagnostic> {
        if let Entry::Vacant(e) = self.data.entry(h) {
            let group = src.data_group(&h)?;
            for i in 0..group.len() as u32 {
                self.data_names.insert((h, i), src.data_name(&h, i)?);
            }
            e.insert(group);
        }
        Ok(())
    }

    /// Loads the effect `h`, unless it is already here.
    pub fn add_effect(&mut self, src: &dyn Source, h: Hash) -> Result<(), Diagnostic> {
        if let Entry::Vacant(e) = self.effects.entry(h) {
            e.insert(src.effect(&h)?);
        }
        Ok(())
    }
}

/// Loads everything `entry` reaches.
pub fn collect(src: &dyn Source, entry: &HDef) -> Result<Collected, Diagnostic> {
    let mut c = Collected::default();
    c.add_data(src, alang_store::prelude_hash())?;
    c.add_data(src, alang_store::net_prelude_hash())?;
    let mut refs = Refs::default();
    refs.core(&entry.body);
    loop {
        for h in std::mem::take(&mut refs.data) {
            c.add_data(src, h)?;
        }
        for h in std::mem::take(&mut refs.effects) {
            c.add_effect(src, h)?;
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
    effects: Vec<Hash>,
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
            HCore::Op { effect, .. } => self.effects.push(*effect),
            HCore::Handle {
                effect,
                body,
                clauses,
                ret,
                ..
            } => {
                self.effects.push(*effect);
                self.core(body);
                clauses
                    .iter()
                    .chain(ret.as_deref())
                    .for_each(|c| self.core(c));
            }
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
