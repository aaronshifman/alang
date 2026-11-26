//! Hashing a whole checked batch.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap};

use alang_syntax::TopLevel;
use alang_types::{Checked, Core, Ty};

use crate::convert::Ctx;
use crate::effect::{effect_to_hir, hash_effect};
use crate::group::{HashedGroup, hash_data_group, hash_term_group};
use crate::hash::Hash;
use crate::hir::{HData, HDef};

/// Where names from outside the batch live: `(group, index)` of a data type or definition, and
/// the hash of an effect (its group; its member is index 0).
pub trait Resolve {
    fn data(&self, name: &str) -> Option<(Hash, u32)>;
    fn term(&self, name: &str) -> Option<(Hash, u32)>;
    fn effect(&self, _name: &str) -> Option<Hash> {
        None
    }
}

/// A resolver that knows nothing (for self-contained batches).
pub struct NoExternal;

impl Resolve for NoExternal {
    fn data(&self, _: &str) -> Option<(Hash, u32)> {
        None
    }

    fn term(&self, _: &str) -> Option<(Hash, u32)> {
        None
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HashError {
    /// A name the batch refers to that neither the batch nor the resolver defines.
    Unresolved { kind: &'static str, name: String },
    /// A type variable or skolem in finalized Core (a checker bug).
    Unfinalized,
    /// `forms` and `checked` disagree: `forms` names something `checked` does not contain.
    Inconsistent(String),
    /// Two effect names the batch defines or mentions together that the checker sees as
    /// different effects but that hash the same (H25): handlers could not tell them apart.
    /// Sorted.
    DuplicateEffect { names: [String; 2] },
}

/// The hint of `store.duplicate_effect` (H25).
pub(crate) const DUPLICATE_EFFECT_HINT: &str =
    "they are the same effect by content: use one name, or make their operations differ";

/// A resolver that records the effect names it resolves, so `hash_batch` can check that the
/// effects a batch mentions are distinct by hash (H25).
struct Recording<'a> {
    inner: &'a dyn Resolve,
    effects: RefCell<BTreeMap<String, Hash>>,
}

impl Resolve for Recording<'_> {
    fn data(&self, name: &str) -> Option<(Hash, u32)> {
        self.inner.data(name)
    }

    fn term(&self, name: &str) -> Option<(Hash, u32)> {
        self.inner.term(name)
    }

    fn effect(&self, name: &str) -> Option<Hash> {
        let h = self.inner.effect(name)?;
        self.effects.borrow_mut().insert(name.to_string(), h);
        Some(h)
    }
}

/// Fails if two of `names` share a hash (H25).
fn distinct_effects<'a>(
    names: impl IntoIterator<Item = (&'a String, &'a Hash)>,
) -> Result<(), HashError> {
    let mut by_hash: BTreeMap<Hash, &String> = BTreeMap::new();
    for (n, h) in names {
        match by_hash.get(h) {
            Some(other) if *other != n => {
                let mut names = [(*other).clone(), n.clone()];
                names.sort();
                return Err(HashError::DuplicateEffect { names });
            }
            _ => {
                by_hash.insert(*h, n);
            }
        }
    }
    Ok(())
}

/// A hashed batch: its groups in dependency order, and where each name it defines lives.
#[derive(Debug, Clone)]
pub struct HashedBatch {
    pub data_groups: Vec<HashedGroup<HData>>,
    pub term_groups: Vec<HashedGroup<HDef>>,
    /// `(name, group, index)` for each data type the batch defines, in source order.
    pub data_names: Vec<(String, Hash, u32)>,
    /// `(name, group, index)` for each definition the batch defines, in source order.
    pub term_names: Vec<(String, Hash, u32)>,
    /// `(name, hash, bytes)` for each effect the batch defines, in source order. Each is its
    /// own group, with one member (index 0).
    pub effect_groups: Vec<(String, Hash, Vec<u8>)>,
}

/// Hashes a checked batch. `forms` are the batch's top-level forms (for the order of its data
/// declarations). Names the batch uses without defining are looked up in `external`.
pub fn hash_batch(
    checked: &Checked,
    forms: &[TopLevel],
    external: &dyn Resolve,
) -> Result<HashedBatch, HashError> {
    let recording = Recording {
        inner: external,
        effects: RefCell::new(BTreeMap::new()),
    };
    let external: &dyn Resolve = &recording;
    let data_names: Vec<String> = forms
        .iter()
        .filter_map(|f| match f {
            TopLevel::Data(d) => Some(d.name.clone()),
            TopLevel::Def(_) | TopLevel::Effect(_) => None,
        })
        .collect();
    let effect_names: Vec<String> = forms
        .iter()
        .filter_map(|f| match f {
            TopLevel::Effect(e) => Some(e.name.clone()),
            TopLevel::Def(_) | TopLevel::Data(_) => None,
        })
        .collect();
    let mut data_map: HashMap<String, (Hash, u32)> = HashMap::new();
    let mut effect_map: HashMap<String, Hash> = HashMap::new();
    let mut effect_bytes: HashMap<String, (Hash, Vec<u8>)> = HashMap::new();
    let term_map_empty: HashMap<String, (Hash, u32)> = HashMap::new();
    let mut data_groups = Vec::new();

    // Data types and effects, one strongly connected component at a time (H11): nodes
    // `0..data_names.len()` are data types, the rest effects. An effect is never in a cycle
    // (H4), so it is always hashed before anything that mentions it.
    let nodes: Vec<&String> = data_names.iter().chain(&effect_names).collect();
    let type_deps: Vec<Vec<usize>> = nodes
        .iter()
        .enumerate()
        .map(|(i, n)| {
            let mut refs = BTreeSet::new();
            if i < data_names.len() {
                if let Some(d) = checked.env.data(n) {
                    for c in &d.ctors {
                        c.fields
                            .iter()
                            .chain(&c.result)
                            .for_each(|t| type_names(t, &mut refs));
                    }
                }
            } else if let Some(e) = checked.env.effect(n) {
                for o in &e.ops {
                    o.params
                        .iter()
                        .chain([&o.result])
                        .for_each(|t| type_names(t, &mut refs));
                }
            }
            refs.iter()
                .filter_map(|r| nodes.iter().position(|m| *m == r))
                .collect()
        })
        .collect();
    for comp in sccs(&type_deps) {
        if let Some(&e) = comp.iter().find(|&&i| i >= data_names.len()) {
            let name = nodes[e];
            if comp.len() > 1 || type_deps[e].contains(&e) {
                return Err(HashError::Inconsistent(format!("recursive effect {name}")));
            }
            let info = checked
                .env
                .effect(name)
                .ok_or_else(|| HashError::Inconsistent(name.clone()))?;
            let ctx = Ctx {
                data_local: &[],
                term_local: &[],
                data: &data_map,
                terms: &term_map_empty,
                effects: &effect_map,
                external,
            };
            let (hash, bytes) = hash_effect(&effect_to_hir(&ctx, info)?);
            effect_map.insert(name.clone(), hash);
            effect_bytes.insert(name.clone(), (hash, bytes));
            continue;
        }
        let mut names: Vec<String> = comp.iter().map(|&i| data_names[i].clone()).collect();
        names.sort();
        let members = {
            let ctx = Ctx {
                data_local: &names,
                term_local: &[],
                data: &data_map,
                terms: &term_map_empty,
                effects: &effect_map,
                external,
            };
            names
                .iter()
                .map(|n| {
                    let info = checked
                        .env
                        .data(n)
                        .ok_or_else(|| HashError::Inconsistent(n.clone()))?;
                    ctx.data(info)
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        let (group, idx) = hash_data_group(members);
        for (n, i) in names.iter().zip(idx) {
            data_map.insert(n.clone(), (group.hash, i));
        }
        data_groups.push(group);
    }

    // Effects the batch defines are defined together, so they must differ by hash (H25).
    distinct_effects(
        effect_names
            .iter()
            .map(|n| (n, &effect_map[n]))
            .chain(recording.effects.borrow().iter()),
    )?;

    // Definitions, likewise.
    let term_names: Vec<String> = checked.defs.iter().map(|d| d.name.clone()).collect();
    let term_deps: Vec<Vec<usize>> = checked
        .defs
        .iter()
        .map(|d| {
            let mut refs = BTreeSet::new();
            global_names(&d.body, &mut refs);
            refs.iter()
                .filter_map(|r| term_names.iter().position(|m| m == r))
                .collect()
        })
        .collect();
    let mut term_map: HashMap<String, (Hash, u32)> = HashMap::new();
    let mut term_groups = Vec::new();
    for comp in sccs(&term_deps) {
        let mut members_idx = comp.clone();
        members_idx.sort_by(|a, b| term_names[*a].cmp(&term_names[*b]));
        let names: Vec<String> = members_idx.iter().map(|&i| term_names[i].clone()).collect();
        let members = {
            let ctx = Ctx {
                data_local: &[],
                term_local: &names,
                data: &data_map,
                terms: &term_map,
                effects: &effect_map,
                external,
            };
            members_idx
                .iter()
                .map(|&i| ctx.def(&checked.defs[i]))
                .collect::<Result<Vec<_>, _>>()?
        };
        let (group, idx) = hash_term_group(members);
        for (n, i) in names.iter().zip(idx) {
            term_map.insert(n.clone(), (group.hash, i));
        }
        term_groups.push(group);
    }

    // ... and so must every effect it mentions (H25).
    distinct_effects(
        effect_names
            .iter()
            .map(|n| (n, &effect_map[n]))
            .chain(recording.effects.borrow().iter()),
    )?;

    Ok(HashedBatch {
        data_names: data_names
            .iter()
            .map(|n| (n.clone(), data_map[n].0, data_map[n].1))
            .collect(),
        term_names: term_names
            .iter()
            .map(|n| (n.clone(), term_map[n].0, term_map[n].1))
            .collect(),
        effect_groups: effect_names
            .iter()
            .map(|n| {
                let (h, b) = effect_bytes.remove(n).expect("every effect is hashed");
                (n.clone(), h, b)
            })
            .collect(),
        data_groups,
        term_groups,
    })
}

fn type_names(t: &Ty, out: &mut BTreeSet<String>) {
    match t {
        Ty::Con(n, args) => {
            out.insert(n.clone());
            args.iter().for_each(|a| type_names(a, out));
        }
        Ty::Fun(a, e, r) => {
            type_names(a, out);
            type_names(e, out);
            type_names(r, out);
        }
        // A user label names its effect, and its arguments may name data types and effects.
        Ty::Row(_, user, tail) => {
            for l in user {
                out.insert(l.name.clone());
                l.args.iter().for_each(|a| type_names(a, out));
            }
            if let Some(t) = tail {
                type_names(t, out);
            }
        }
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::RowGen(_) => {}
    }
}

fn global_names(c: &Core, out: &mut BTreeSet<String>) {
    match c {
        Core::Global { name, .. } => {
            out.insert(name.clone());
        }
        // An operation refers to its effect, not to a global.
        Core::Lit(_) | Core::Local { .. } | Core::Builtin { .. } | Core::Op { .. } => {}
        Core::Ctor { args, .. } => args.iter().for_each(|a| global_names(a, out)),
        Core::App(a, b) => {
            global_names(a, out);
            global_names(b, out);
        }
        Core::Lam { body, .. } | Core::Quote(body) | Core::Splice(body) => global_names(body, out),
        Core::Let { value, body, .. } => {
            global_names(value, out);
            global_names(body, out);
        }
        Core::If(a, b, c) => {
            global_names(a, out);
            global_names(b, out);
            global_names(c, out);
        }
        Core::Match { scrut, arms, .. } => {
            global_names(scrut, out);
            arms.iter().for_each(|a| global_names(&a.body, out));
        }
        Core::Handle {
            body, clauses, ret, ..
        } => {
            global_names(body, out);
            clauses.iter().for_each(|c| global_names(c, out));
            if let Some(r) = ret {
                global_names(r, out);
            }
        }
    }
}

/// Tarjan's algorithm: `deps[i]` lists what `i` depends on. Components come out dependencies
/// first.
fn sccs(deps: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct St<'a> {
        deps: &'a [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(s: &mut St<'_>, v: usize) {
        s.index[v] = Some(s.next);
        s.low[v] = s.next;
        s.next += 1;
        s.stack.push(v);
        s.on_stack[v] = true;
        let deps = s.deps;
        for &w in &deps[v] {
            match s.index[w] {
                None => {
                    visit(s, w);
                    s.low[v] = s.low[v].min(s.low[w]);
                }
                Some(iw) if s.on_stack[w] => s.low[v] = s.low[v].min(iw),
                Some(_) => {}
            }
        }
        if Some(s.low[v]) == s.index[v] {
            let mut comp = Vec::new();
            loop {
                let w = s.stack.pop().expect("v is on the stack");
                s.on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort();
            s.out.push(comp);
        }
    }
    let n = deps.len();
    let mut s = St {
        deps,
        index: vec![None; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for v in 0..n {
        if s.index[v].is_none() {
            visit(&mut s, v);
        }
    }
    s.out
}
