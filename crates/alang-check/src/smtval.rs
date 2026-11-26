//! Decoded solver values ([`SVal`]) as generated values ([`Val`]), so a model can be replayed,
//! shrunk and shown like any other input.

use std::collections::HashMap;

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
}

impl CtorNames {
    /// The names `cx` gives every constructor.
    pub fn new(cx: &EvalContext) -> CtorNames {
        let mut names = HashMap::new();
        for (ty, name, index) in env_ctors(cx) {
            let Ok(index) = u32::try_from(index) else {
                continue;
            };
            let old = names.insert((ty, index), name.to_string());
            debug_assert!(old.is_none(), "two names for constructor {index} of {ty:?}");
        }
        CtorNames { names }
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
