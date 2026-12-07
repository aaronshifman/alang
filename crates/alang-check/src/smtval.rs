//! Decoded solver values ([`SVal`]) as generated values ([`Val`]), so a model can be replayed,
//! shrunk and shown like any other input.

use std::collections::HashMap;
use std::collections::hash_map::Entry;

use alang_smt::SVal;
use alang_store::{EvalContext, Hash};

use crate::val::Val;

/// Every constructor the environment names: its data member, its name, and its declaration
/// index. Shared with `Harness::from_body`, which maps the same names to program ids.
pub(crate) fn env_ctors(cx: &EvalContext) -> impl Iterator<Item = ((Hash, u32), &str, usize)> {
    cx.env()
        .ctors
        .iter()
        .filter_map(|(name, (type_name, index))| {
            Some((cx.resolver().data(type_name)?, name.as_str(), *index))
        })
}

/// The environment's constructor names by data member and declaration index, for turning
/// models into values. Build it once per environment.
#[doc(hidden)]
pub struct CtorNames {
    names: HashMap<((Hash, u32), u32), String>,
    /// Each data type's generate-via pseudo-constructor name (V5.1 item 2).
    vias: HashMap<(Hash, u32), String>,
}

impl CtorNames {
    /// The names `cx` gives every constructor. One data member can have several names: a
    /// user's `List` with std's shape is the same member as `lib.std.list.List`. Each
    /// constructor then gets its most visible name ([`visibility`]), so a decoded value reads
    /// as the user wrote it and evaluates when pasted back.
    pub fn new(cx: &EvalContext) -> CtorNames {
        let mut names: HashMap<((Hash, u32), u32), String> = HashMap::new();
        for (ty, name, index) in env_ctors(cx) {
            let Ok(index) = u32::try_from(index) else {
                continue;
            };
            match names.entry((ty, index)) {
                Entry::Vacant(e) => {
                    e.insert(name.to_string());
                }
                Entry::Occupied(mut e) => {
                    if visibility(name) < visibility(e.get()) {
                        e.insert(name.to_string());
                    }
                }
            }
        }
        // A twin's generate-via is the canonical twin's, so every name of a member gives the
        // same one (A1.5); the most visible name is kept so the choice is deterministic.
        let mut vias: HashMap<(Hash, u32), (String, String)> = HashMap::new();
        for n in cx.env().types.keys() {
            let (Some(ty), Some(c)) = (
                cx.resolver().data(n),
                cx.env().data(n).and_then(|d| d.via_ctor.as_deref()),
            ) else {
                continue;
            };
            match vias.entry(ty) {
                Entry::Vacant(e) => {
                    e.insert((n.clone(), c.name.clone()));
                }
                Entry::Occupied(mut e) => {
                    if visibility(n) < visibility(&e.get().0) {
                        e.insert((n.clone(), c.name.clone()));
                    }
                }
            }
        }
        let vias = vias.into_iter().map(|(ty, (_, f))| (ty, f)).collect();
        CtorNames { names, vias }
    }

    /// V5.1 item 2: the generate-via pseudo-constructor of data member `ty`, which a decoded
    /// representation of an opaque input is wrapped in, or None when it has none.
    pub fn via(&self, ty: (Hash, u32)) -> Option<&str> {
        self.vias.get(&ty).map(String::as_str)
    }

    /// `v` as a `Val`, naming constructors as the environment does (as `Harness` maps them).
    /// Fails for a constructor the environment does not name. Iterative, so a deep value
    /// cannot overflow the stack here.
    pub fn to_val(&self, v: &SVal) -> Result<Val, String> {
        // Work: a value to convert, or a constructor to build from the last `arity` results.
        enum Task<'v> {
            Convert(&'v SVal),
            Build((Hash, u32), String, usize),
        }
        let mut work = vec![Task::Convert(v)];
        let mut done: Vec<Val> = Vec::new();
        while let Some(t) = work.pop() {
            match t {
                Task::Convert(v) => match v {
                    SVal::Int(n) => done.push(Val::Int(*n)),
                    SVal::Bool(b) => done.push(Val::Bool(*b)),
                    SVal::Char(c) => done.push(Val::Char(*c)),
                    SVal::Unit => done.push(Val::Unit),
                    SVal::Ctor { ty, index, args } => {
                        let name = self.names.get(&(*ty, *index)).ok_or_else(|| {
                            format!("internal: no constructor {index} of data {}#{}", ty.0, ty.1)
                        })?;
                        work.push(Task::Build(*ty, name.clone(), args.len()));
                        work.extend(args.iter().rev().map(Task::Convert));
                    }
                },
                Task::Build(ty, name, arity) => {
                    let args = done.split_off(done.len() - arity);
                    done.push(Val::Ctor { ty, name, args });
                }
            }
        }
        done.pop()
            .ok_or_else(|| "internal: nothing was converted".into())
    }
}

/// How visible a constructor's full name is, smaller first: a name outside libraries before
/// one under `lib.`, a public one before one with an `internal` segment, fewer namespace
/// segments first, then the name itself (so the choice never depends on iteration order).
fn visibility(name: &str) -> (bool, bool, usize, &str) {
    (
        name.starts_with("lib."),
        name.split('.').any(|s| s == "internal"),
        name.split('.').count(),
        name,
    )
}

#[cfg(test)]
mod tests {
    use super::visibility;

    #[test]
    fn the_most_visible_name_comes_first() {
        let mut names = [
            "lib.std.list.Cons",
            "geo.internal.Cons",
            "geo.Cons",
            "b.Cons",
            "Cons",
        ];
        names.sort_by_key(|n| visibility(n));
        assert_eq!(
            names,
            [
                "Cons",
                "b.Cons",
                "geo.Cons",
                "geo.internal.Cons",
                "lib.std.list.Cons"
            ]
        );
    }
}
