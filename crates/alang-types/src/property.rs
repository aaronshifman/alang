//! What properties (specs and laws) need from types: their generated parameters, and which types
//! can be generated.

use crate::env::Env;
use crate::ty::{Ty, subst_gen};

/// The parameter types of a property of type `t`, or `None` if `t` does not end in `Bool`. With
/// `has_self`, the first parameter (a spec's implementation under test) is skipped. Quantified
/// variables must already be replaced; properties default them to `Int`.
pub fn property_params(t: &Ty, has_self: bool) -> Option<Vec<Ty>> {
    let mut cur = t;
    if has_self {
        let Ty::Fun(_, r) = cur else { return None };
        cur = r;
    }
    let mut params = Vec::new();
    loop {
        match cur {
            Ty::Con(n, args) if n == "Bool" && args.is_empty() => return Some(params),
            Ty::Fun(a, r) => {
                params.push((**a).clone());
                cur = r;
            }
            _ => return None,
        }
    }
}

/// Whether a value of type `field` can contain a value of the data type `target`: `field`
/// mentions `target`, directly or through the constructors of the data types it mentions.
pub fn reaches(env: &Env, field: &Ty, target: &str) -> bool {
    let mut seen: Vec<String> = Vec::new();
    let mut work = vec![field.clone()];
    while let Some(t) = work.pop() {
        match t {
            Ty::Con(n, args) => {
                if n == target {
                    return true;
                }
                work.extend(args);
                if let Some(d) = env.data(&n)
                    && !seen.contains(&n)
                {
                    seen.push(n.clone());
                    for c in &d.ctors {
                        work.extend(c.fields.iter().cloned());
                    }
                }
            }
            Ty::Fun(a, r) => {
                work.push(*a);
                work.push(*r);
            }
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) => {}
        }
    }
    false
}

/// How many nested data types `generatable` follows. Polymorphic recursion can produce
/// unboundedly many distinct types; past this depth they are assumed fine (generation is
/// size-bounded anyway).
const MAX_GEN_DEPTH: usize = 64;

/// Whether values of type `t` can be generated: `Ok`, or why not. Functions, `Ref` and `Code`
/// cannot be, nor a data type with no constructors or whose every constructor can contain the
/// type itself (generation could not stop). Type variables are generated as `Int`.
pub fn generatable(env: &Env, t: &Ty) -> Result<(), String> {
    gen_ok(env, t, &mut Vec::new())
}

fn gen_ok(env: &Env, t: &Ty, seen: &mut Vec<Ty>) -> Result<(), String> {
    match t {
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) => Ok(()),
        Ty::Fun(..) => Err("functions cannot be generated".into()),
        Ty::Con(n, args) => match n.as_str() {
            "Int" | "Float" | "Bool" | "Char" | "String" | "Unit" => Ok(()),
            "Array" => gen_ok(env, &args[0], seen),
            "Ref" | "Code" => Err(format!("`{n}` values cannot be generated")),
            _ => {
                if seen.contains(t) || seen.len() >= MAX_GEN_DEPTH {
                    return Ok(());
                }
                let Some(d) = env.data(n) else {
                    return Err(format!("`{n}` values cannot be generated"));
                };
                if d.ctors.is_empty() {
                    return Err(format!("`{n}` has no constructors"));
                }
                if !d
                    .ctors
                    .iter()
                    .any(|c| !c.fields.iter().any(|f| reaches(env, f, n)))
                {
                    return Err(format!(
                        "every constructor of `{n}` can contain a `{n}`, so generation could not stop"
                    ));
                }
                seen.push(t.clone());
                for c in &d.ctors {
                    // An ordinary constructor's variables are the type's parameters; a GADT
                    // constructor's are its own, and are checked at `Int`.
                    let vars: Vec<Ty> = (0..c.scheme.vars.len())
                        .map(|i| match args.get(i) {
                            Some(a) if !c.refines() => a.clone(),
                            _ => Ty::int(),
                        })
                        .collect();
                    for f in &c.fields {
                        gen_ok(env, &subst_gen(f, &vars), seen)?;
                    }
                }
                Ok(())
            }
        },
    }
}
