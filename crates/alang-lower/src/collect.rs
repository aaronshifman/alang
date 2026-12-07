//! The definitions and data types a program needs: everything reachable from its entry.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet};

use alang_store::{Codebase, HCore, HData, HDef, HPat, Hash, TermRef, TyRef};
use alang_syntax::{Diagnostic, namespace_of, qualify};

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
    /// The member that serves the data member `data` as its canonical-via function, which its
    /// option names `name` (in full): for an old version of a type, the old function that
    /// takes that version. By default, the current binding.
    fn canonical_member(
        &self,
        name: &str,
        data: (Hash, u32),
    ) -> Result<Option<(Hash, u32)>, Diagnostic> {
        let _ = data;
        self.term_member(name)
    }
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

    fn canonical_member(
        &self,
        name: &str,
        data: (Hash, u32),
    ) -> Result<Option<(Hash, u32)>, Diagnostic> {
        let data = alang_store::MemberRef {
            hash: data.0,
            idx: data.1,
        };
        Ok(self
            .via_member_for(name, data, alang_store::ViaRole::Canonical)?
            .map(|m| (m.hash, m.idx)))
    }
}

/// A top-level definition the program uses.
#[derive(Debug, Clone)]
pub struct Member {
    pub name: String,
    pub def: HDef,
}

/// A collected type's canonical-via function (L1).
#[derive(Debug, Clone, PartialEq)]
pub struct Canonical {
    /// The function's member.
    pub fun: (Hash, u32),
    /// The type's generate-via function's name relative to its namespace (for `show`, A7).
    pub generate_via: Option<String>,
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
    /// Each type in `data` with a canonical-via function (L1). The function and what it
    /// reaches are collected with the type.
    pub canonical: BTreeMap<(Hash, u32), Canonical>,
    /// Members a harness applies to values it builds (generate-via functions): lowering gives
    /// each a 1-ary function (`Program.applied`).
    pub applied: BTreeSet<(Hash, u32)>,
}

impl Collected {
    /// Loads the data group `h` and the names of its types, unless it is already here, with
    /// the canonical-via functions of its types and what they reach.
    pub fn add_data(&mut self, src: &dyn Source, h: Hash) -> Result<(), Diagnostic> {
        let Entry::Vacant(e) = self.data.entry(h) else {
            return Ok(());
        };
        let group = e.insert(src.data_group(&h)?);
        let vias: Vec<(u32, Option<String>, Option<String>)> = group
            .iter()
            .enumerate()
            .map(|(i, d)| {
                let o = &d.options;
                (i as u32, o.canonical_via.clone(), o.generate_via.clone())
            })
            .collect();
        for (i, canonical_via, generate_via) in vias {
            let name = src.data_name(&h, i)?;
            self.data_names.insert((h, i), name.clone());
            if let Some(rel) = canonical_via {
                let g = via_member(src, (h, i), &name, &rel)?;
                self.canonical.insert(
                    (h, i),
                    Canonical {
                        fun: g,
                        generate_via,
                    },
                );
                self.add_terms(src, g.0)?;
            }
        }
        Ok(())
    }

    /// Loads the member `m`, and what it reaches, for a harness to apply (`applied`).
    pub fn add_applied(&mut self, src: &dyn Source, m: (Hash, u32)) -> Result<(), Diagnostic> {
        self.add_terms(src, m.0)?;
        self.applied.insert(m);
        Ok(())
    }

    /// Loads the term group `h` and everything it reaches.
    fn add_terms(&mut self, src: &dyn Source, h: Hash) -> Result<(), Diagnostic> {
        let mut refs = Refs::default();
        refs.terms.push(h);
        self.close(src, refs)
    }

    /// Loads everything `refs` names, and everything that reaches, transitively.
    fn close(&mut self, src: &dyn Source, mut refs: Refs) -> Result<(), Diagnostic> {
        loop {
            for h in std::mem::take(&mut refs.data) {
                self.add_data(src, h)?;
            }
            for h in std::mem::take(&mut refs.effects) {
                self.add_effect(src, h)?;
            }
            let Some(h) = refs.terms.pop() else {
                return Ok(());
            };
            if self.terms.contains_key(&(h, 0)) {
                continue;
            }
            let defs = src.term_group(&h)?;
            for d in &defs {
                refs.core(&d.body);
            }
            for (i, def) in defs.into_iter().enumerate() {
                let name = src.term_name(&h, i as u32)?;
                self.terms.insert((h, i as u32), Member { name, def });
            }
        }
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
    c.add_data(src, alang_store::tls_prelude_hash())?;
    let mut refs = Refs::default();
    refs.core(&entry.body);
    c.close(src, refs)?;
    Ok(c)
}

/// The canonical-via function of the data member `m`, known as `data`, whose option names it
/// `rel` relative to the type's namespace (A1.2: the type's hash records only the name): the
/// member of that name that takes `m`, so an old version of a type (`T#hash`, in code in todo)
/// keeps its old function. Failing that, a current type takes the name's current binding, and
/// an old version is refused (`lower.via_stale`): the current function takes the new type.
fn via_member(
    src: &dyn Source,
    m: (Hash, u32),
    data: &str,
    rel: &str,
) -> Result<(Hash, u32), Diagnostic> {
    let full = qualify(namespace_of(data), rel);
    if let Some(g) = src.canonical_member(&full, m)? {
        return Ok(g);
    }
    if let Some((base, _)) = data.split_once('#')
        && src.term_member(&full)?.is_some()
    {
        return Err(Diagnostic::new(
            "lower.via_stale",
            format!(
                "`{data}` is an old version of `{base}`, used by code in todo; its canonical-via `{full}` now takes the new `{base}`"
            ),
        )
        .hint(format!(
            "fix the definitions in todo that use the old `{base}`, or update `{base}` back"
        )));
    }
    src.term_member(&full)?.ok_or_else(|| {
        Diagnostic::new(
            "lower.via_unbound",
            format!("the canonical-via function `{full}` of `{data}` is not defined"),
        )
        .hint(format!(
            "define `{full}` again, or update `{data}` to name a defined function in \
             `(canonical-via …)`"
        ))
    })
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
            HCore::LetRec { binds, body } => {
                for b in binds {
                    self.core(&b.value);
                }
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
            | HCore::Builtin { .. }
            | HCore::Hole { .. } => {}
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
