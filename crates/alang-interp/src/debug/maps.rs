//! The source maps a session locates its stops with.

use std::collections::{BTreeSet, HashMap};

use alang_lower::{Fun, Program};
use alang_store::{Codebase, HDef, Hash, NodeId, SourceMap};

/// The source maps of a program's members and entry, and their display names.
pub struct Maps {
    members: HashMap<(Hash, u32), SourceMap>,
    /// Every member's name, including those without a map.
    names: HashMap<(Hash, u32), String>,
    entry: Option<SourceMap>,
}

impl Maps {
    /// Builds a map for every member `prog` lowered (a member whose map fails gets none), and
    /// for the entry when `entry` (its source and HIR) is given.
    pub fn build(cb: &Codebase, prog: &Program, entry: Option<(&str, &HDef)>) -> Maps {
        // The lowered members, and any other member a function is reported against.
        let keys: BTreeSet<(Hash, u32)> = prog
            .members
            .keys()
            .copied()
            .chain(prog.funs.iter().filter_map(|f| f.origin))
            .collect();
        let mut members = HashMap::new();
        let mut names = HashMap::new();
        for (h, idx) in keys {
            match cb.source_map(&h, idx) {
                Ok(m) => {
                    names.insert((h, idx), m.name().to_string());
                    members.insert((h, idx), m);
                }
                Err(_) => {
                    let name = cb
                        .term_name(&h, idx)
                        .unwrap_or_else(|_| format!("#{}", h.short()));
                    names.insert((h, idx), name);
                }
            }
        }
        Maps {
            members,
            names,
            entry: entry.and_then(|(src, def)| SourceMap::for_expr(src, def, cb).ok()),
        }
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
