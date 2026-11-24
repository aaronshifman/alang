//! What properties (specs and laws) need from types: their generated parameters, and which
//! values of a type can be generated. Generation and `generatable` share one analysis, the
//! minimal height of an instantiated type, so they never disagree.

use crate::env::{CtorInfo, Env};
use crate::ty::{Tvs, Ty, subst_gen};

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

/// `t` with every type variable replaced by `Int` (the default for properties).
pub fn ints(t: &Ty) -> Ty {
    match t {
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) => Ty::int(),
        Ty::Con(n, args) => Ty::Con(n.clone(), args.iter().map(ints).collect()),
        Ty::Fun(a, r) => Ty::fun(ints(a), ints(r)),
    }
}

/// The field types of `ctor` when building a value of type `(T args...)`, or `None` if it cannot
/// build that type (a GADT constructor with another index). Variables left open (existentials)
/// are `Int`.
pub fn ctor_fields(env: &Env, ctor: &CtorInfo, args: &[Ty]) -> Option<Vec<Ty>> {
    let mut tvs = Tvs::new();
    let vars: Vec<Ty> = (0..ctor.scheme.vars.len()).map(|_| tvs.fresh(1)).collect();
    let result = Ty::Con(
        ctor.type_name.clone(),
        ctor.result.iter().map(|r| subst_gen(r, &vars)).collect(),
    );
    tvs.unify(
        env,
        &result,
        &Ty::Con(ctor.type_name.clone(), args.to_vec()),
    )
    .ok()?;
    Some(
        ctor.fields
            .iter()
            .map(|f| ints(&tvs.zonk(&subst_gen(f, &vars))))
            .collect(),
    )
}

/// How deeply nested data types may be followed. Polymorphic recursion, such as
/// `(Nest a) = (N a (Nest (List a)))`, produces ever larger types; past this depth a type is
/// treated as not generatable.
const MAX_DEPTH: usize = 64;

/// The height of the smallest value of type `t` (0 for scalars and the empty array), or why `t`
/// has no value that can be generated. `stack` holds the data types being sized, outermost
/// first; meeting one again is a cycle that cannot end a value.
fn height(env: &Env, t: &Ty, stack: &mut Vec<Ty>) -> Result<u32, String> {
    match t {
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) => Ok(0),
        Ty::Fun(..) => Err("functions cannot be generated".into()),
        Ty::Con(n, _) => match n.as_str() {
            "Int" | "Float" | "Bool" | "Char" | "String" | "Unit" | "Array" => Ok(0),
            "Ref" | "Code" => Err(format!("`{n}` values cannot be generated")),
            _ => Ok(sized_ctors(env, t, stack)?
                .into_iter()
                .map(|(h, _, _)| h)
                .min()
                .expect("sized_ctors returns at least one constructor")),
        },
    }
}

/// A constructor that can build a type, with the height of its smallest value and its fields.
type Sized<'e> = (u32, &'e CtorInfo, Vec<Ty>);

/// The constructors that can build the data type `t`, each with its field types and the height
/// of its smallest value: only those whose fields can all be generated. Fails, with the reason,
/// when there are none.
fn sized_ctors<'e>(env: &'e Env, t: &Ty, stack: &mut Vec<Ty>) -> Result<Vec<Sized<'e>>, String> {
    let Ty::Con(n, args) = t else {
        return Err(format!("`{t:?}` is not a data type"));
    };
    let Some(d) = env.data(n) else {
        return Err(format!("`{n}` values cannot be generated"));
    };
    if d.ctors.is_empty() {
        return Err(format!("`{n}` has no constructors"));
    }
    if stack.contains(t) {
        return Err(format!(
            "every constructor of `{n}` can contain a `{n}`, so generation could not stop"
        ));
    }
    if stack.len() >= MAX_DEPTH {
        return Err(format!("`{n}` nests too deeply to generate"));
    }
    stack.push(t.clone());
    let mut out = Vec::new();
    let mut last_err = None;
    let mut fitting = 0;
    for c in &d.ctors {
        let Some(fields) = ctor_fields(env, c, args) else {
            continue;
        };
        fitting += 1;
        let mut h = 0;
        let mut ok = true;
        for f in &fields {
            match height(env, f, stack) {
                Ok(fh) => h = h.max(fh),
                Err(e) => {
                    last_err = Some(e);
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            out.push((h + 1, c, fields));
        }
    }
    stack.pop();
    if !out.is_empty() {
        return Ok(out);
    }
    Err(match (fitting, last_err) {
        (0, _) => format!("no constructor of `{n}` builds this instance of it"),
        (1, Some(e)) => e,
        _ => format!(
            "every constructor of `{n}` needs a value that cannot be generated, or can contain a `{n}`"
        ),
    })
}

/// The constructors generation may choose for a value of the data type `t`, with their field
/// types: those that can build `t` and whose fields can each be generated on their own (a field
/// may be `t` itself, as in `Cons`, when `t` has some finite value).
pub fn usable_ctors<'e>(env: &'e Env, t: &Ty) -> Vec<(&'e CtorInfo, Vec<Ty>)> {
    let (Ty::Con(n, args), Ok(_)) = (t, height(env, t, &mut Vec::new())) else {
        return Vec::new();
    };
    let Some(d) = env.data(n) else {
        return Vec::new();
    };
    d.ctors
        .iter()
        .filter_map(|c| {
            let fields = ctor_fields(env, c, args)?;
            fields
                .iter()
                .all(|f| height(env, f, &mut Vec::new()).is_ok())
                .then_some((c, fields))
        })
        .collect()
}

/// The constructor of the data type `t` with the smallest values, and its field types: what
/// generation and shrinking use when the size has run out. Following it, heights strictly
/// decrease, so a value built this way is finite. The first such constructor wins ties.
pub fn base_ctor<'e>(env: &'e Env, t: &Ty) -> Option<(&'e CtorInfo, Vec<Ty>)> {
    let cs = sized_ctors(env, t, &mut Vec::new()).ok()?;
    let best = cs.iter().map(|(h, _, _)| *h).min()?;
    cs.into_iter()
        .find(|(h, _, _)| *h == best)
        .map(|(_, c, fs)| (c, fs))
}

/// Whether values of type `t` can be generated: `Ok`, or why not. Functions, `Ref` and `Code`
/// cannot be, nor a data type none of whose constructors (at this instance) leads to a finite
/// value made only of generatable parts. Type variables are generated as `Int`.
pub fn generatable(env: &Env, t: &Ty) -> Result<(), String> {
    height(env, &ints(t), &mut Vec::new()).map(|_| ())
}
