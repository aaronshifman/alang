//! Decoded solver values ([`SVal`]) as generated values ([`Val`]), so a model can be replayed,
//! shrunk and shown like any other input.

use std::collections::HashMap;

use alang_smt::SVal;
use alang_store::{EvalContext, Hash};

use crate::val::Val;

/// `v` as a `Val`, naming constructors as the environment does (as `Harness` maps them): a
/// constructor is found by its data member and declaration index. Fails for a constructor the
/// environment does not name. Iterative, so a deep value cannot overflow the stack here.
#[doc(hidden)]
pub fn to_val(cx: &EvalContext, v: &SVal) -> Result<Val, String> {
    let mut names: HashMap<((Hash, u32), u32), &str> = HashMap::new();
    for (name, (type_name, index)) in &cx.env().ctors {
        let (Some(ty), Ok(index)) = (cx.resolver().data(type_name), u32::try_from(*index)) else {
            continue;
        };
        names.insert((ty, index), name);
    }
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
                    let name = names.get(&(*ty, *index)).ok_or_else(|| {
                        format!("no constructor {index} of data {}#{}", ty.0, ty.1)
                    })?;
                    work.push(Task::Build(*ty, name.to_string(), args.len()));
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
