//! The source maps a session locates its stops with.

use std::collections::{BTreeSet, HashMap, HashSet};

use alang_lower::{Fun, Program};
use alang_store::{Codebase, HDef, Hash, NodeId, Redefinition, SourceMap};

/// The source maps of a program's members and entry, and their display names.
#[derive(Clone)]
pub struct Maps {
    members: HashMap<(Hash, u32), SourceMap>,
    /// Every member's name, including those without a map.
    names: HashMap<(Hash, u32), String>,
    entry: Option<SourceMap>,
    /// Why a member's map (or, under `None`, the entry's) could not be built.
    failed: HashMap<Option<(Hash, u32)>, String>,
    /// The members mapped from a debug session's redefinition, not the store (`extended`).
    redefined: HashSet<(Hash, u32)>,
}

/// The members `prog` lowered, and any other member a function is reported against.
fn member_keys(prog: &Program) -> BTreeSet<(Hash, u32)> {
    prog.members
        .keys()
        .copied()
        .chain(prog.funs.iter().filter_map(|f| f.origin))
        .collect()
}

impl Maps {
    /// Builds a map for every member `prog` lowered (a member whose map fails gets none), and
    /// for the entry when `entry` (its source and HIR) is given.
    pub fn build(cb: &Codebase, prog: &Program, entry: Option<(&str, &HDef)>) -> Maps {
        let mut maps = Maps {
            members: HashMap::new(),
            names: HashMap::new(),
            entry: None,
            failed: HashMap::new(),
            redefined: HashSet::new(),
        };
        for k in member_keys(prog) {
            maps.add_stored(cb, k);
        }
        maps.entry = match entry.map(|(src, def)| SourceMap::for_expr(src, def, cb)) {
            Some(Ok(m)) => Some(m),
            Some(Err(d)) => {
                maps.failed.insert(None, d.message);
                None
            }
            None => None,
        };
        maps
    }

    /// These maps, with each redefinition in `defs` mapped by its `map` and named as it is,
    /// unless its member is a stored one they map already (D2c B7). An earlier redefinition's
    /// map is replaced, so a redefine back to an earlier version's code quotes the latest
    /// source. Every other member `prog` has (lowered, or reported against) that they lack gets
    /// a map from the store, as `build` makes them.
    pub fn extended(
        &self,
        cb: &Codebase,
        prog: &Program,
        defs: &[((Hash, u32), &Redefinition)],
    ) -> Maps {
        let mut maps = self.clone();
        for (k, r) in defs {
            if maps.names.contains_key(k) && !maps.redefined.contains(k) {
                continue;
            }
            maps.redefined.insert(*k);
            maps.names.insert(*k, r.name.clone());
            maps.members.insert(*k, r.map.clone());
        }
        for k in member_keys(prog) {
            if !maps.names.contains_key(&k) {
                maps.add_stored(cb, k);
            }
        }
        maps
    }

    /// Adds the stored member `k`'s map and name, or, when its map can't be built, its name
    /// and why.
    fn add_stored(&mut self, cb: &Codebase, (h, idx): (Hash, u32)) {
        match cb.source_map(&h, idx) {
            Ok(m) => {
                self.names.insert((h, idx), m.name().to_string());
                self.members.insert((h, idx), m);
            }
            Err(d) => {
                self.failed.insert(Some((h, idx)), d.message);
                let name = cb
                    .term_name(&h, idx)
                    .unwrap_or_else(|_| format!("#{}", h.short()));
                self.names.insert((h, idx), name);
            }
        }
    }

    /// `member` is mapped from a debug session's redefinition (`extended`), not the store.
    /// New code alpha-equal to a stored member these maps had already is that member, mapped
    /// as stored: not redefined.
    pub(crate) fn is_redefined(&self, member: (Hash, u32)) -> bool {
        self.redefined.contains(&member)
    }

    /// Why `member`'s map (`None`: the entry's) could not be built, if it could not.
    pub(crate) fn failure(&self, member: Option<(Hash, u32)>) -> Option<&str> {
        self.failed.get(&member).map(String::as_str)
    }

    /// The map of `member`'s body (`None`: the evaluated expression's).
    pub(crate) fn of_member(&self, member: Option<(Hash, u32)>) -> Option<&SourceMap> {
        match member {
            Some(k) => self.members.get(&k),
            None => self.entry.as_ref(),
        }
    }

    /// The map `fun`'s nodes are numbered in, if it has one.
    pub(crate) fn of(&self, fun: &Fun) -> Option<&SourceMap> {
        match fun.origin {
            Some(_) => self.of_member(fun.origin),
            None if fun.def == "expr" => self.entry.as_ref(),
            None => None,
        }
    }

    /// The map of `member` when `node` is one of its nodes.
    pub(crate) fn with_node(
        &self,
        member: Option<(Hash, u32)>,
        node: NodeId,
    ) -> Option<&SourceMap> {
        self.of_member(member).filter(|m| (node as usize) < m.len())
    }

    /// `member`'s display name: its map's, its current name, or `expr`.
    pub(crate) fn name(&self, member: Option<(Hash, u32)>) -> String {
        match member {
            Some(k) => self
                .names
                .get(&k)
                .cloned()
                .unwrap_or_else(|| format!("#{}", k.0.short())),
            None => "expr".into(),
        }
    }

    /// The name frames of `fun` print with.
    pub(crate) fn fun_name(&self, fun: &Fun) -> String {
        match fun.origin {
            Some(_) => self.name(fun.origin),
            None if fun.def == "expr" => "expr".into(),
            None => fun.name.clone(),
        }
    }
}
