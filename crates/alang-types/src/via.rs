//! The data options' checks (L1): what `generate-via` and `canonical-via` may name, and the
//! pseudo-constructor generation uses (A1, A2).

use std::collections::BTreeSet;

use alang_syntax::Type as SType;
use alang_syntax::{AstPath, Diagnostic, namespace_of, qualify};

use crate::env::{CtorInfo, DataInfo, Env, TypeInfo};
use crate::print::type_text;
use crate::property::generatable;
use crate::ty::{Scheme, Ty};
use crate::unify::ConInfo;

/// Whether `f` may serve the type `t`: it is in `t`'s namespace, or in its `internal`
/// namespace or one below it (A1.1). A sibling such as `ns.sub` is not home.
pub fn via_home(t: &str, f: &str) -> bool {
    let ns = namespace_of(t);
    let fns = namespace_of(f);
    let internal = qualify(ns, "internal");
    fns == ns || fns == internal || fns.starts_with(&format!("{internal}."))
}

/// Whether a value of `t` can hold a `name`, through any data type's fields.
pub fn mentions_type(env: &Env, t: &Ty, name: &str) -> bool {
    fn walk(env: &Env, t: &Ty, name: &str, seen: &mut BTreeSet<String>) -> bool {
        match t {
            Ty::Con(n, args) => {
                if n == name {
                    return true;
                }
                if args.iter().any(|a| walk(env, a, name, seen)) {
                    return true;
                }
                match env.data(n) {
                    Some(d) if seen.insert(n.clone()) => d
                        .ctors
                        .iter()
                        .any(|c| c.fields.iter().any(|f| walk(env, f, name, seen))),
                    _ => false,
                }
            }
            Ty::Fun(a, _, r) => walk(env, a, name, seen) || walk(env, r, name, seen),
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => false,
        }
    }
    walk(env, t, name, &mut BTreeSet::new())
}

/// Whether `t` holds no function, looking through data types (with their parameters
/// first-order) and refusing identity-only built-ins, as `first_order` does.
fn holds_no_function(env: &Env, t: &Ty) -> bool {
    match t {
        Ty::Fun(..) => false,
        Ty::Con(n, xs) => env.con_first_order(n) && xs.iter().all(|x| holds_no_function(env, x)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => true,
    }
}

/// Whether `xs` are `n` distinct quantified variables.
fn distinct_gens(xs: &[Ty], n: usize) -> bool {
    let mut seen = BTreeSet::new();
    xs.len() == n
        && xs
            .iter()
            .all(|x| matches!(x, Ty::Gen(i) if seen.insert(*i)))
}

fn gens_of(t: &Ty, out: &mut BTreeSet<u32>) {
    match t {
        Ty::Gen(i) => {
            out.insert(*i);
        }
        Ty::Con(_, xs) => xs.iter().for_each(|x| gens_of(x, out)),
        Ty::Fun(a, e, r) => {
            gens_of(a, out);
            gens_of(e, out);
            gens_of(r, out);
        }
        Ty::Row(_, us, _) => us
            .iter()
            .flat_map(|u| &u.args)
            .for_each(|x| gens_of(x, out)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::RowGen(_) => {}
    }
}

/// Whether an arrow's row is pure: no built-in or user labels (its tail may stay open).
fn pure_row(row: &Ty) -> bool {
    match row {
        Ty::Row(labels, users, _) => labels.is_empty() && users.is_empty(),
        _ => true,
    }
}

/// The pseudo-constructor of `d` from `f`'s scheme (A2), or `None` when f is not a
/// one-argument function returning `d`'s type.
fn via_ctor(d: &DataInfo, f: &str, s: &Scheme) -> Option<CtorInfo> {
    let Ty::Fun(arg, _, res) = &s.ty else {
        return None;
    };
    let Ty::Con(n, result) = res.as_ref() else {
        return None;
    };
    (n == &d.name).then(|| CtorInfo {
        name: f.to_string(),
        type_name: d.name.clone(),
        index: d.ctors.len(),
        fields: vec![(**arg).clone()],
        result: result.clone(),
        scheme: Scheme {
            vars: s.vars.clone(),
            rows: s.rows,
            task_rows: vec![],
            ty: Ty::fun_n(vec![(**arg).clone()], res.as_ref().clone()),
        },
    })
}

/// Fills every data type's `via_ctor` from the current globals: `None` when it has no
/// `generate-via`, or the definition it names is missing or has the wrong shape.
pub fn attach_via_ctors(env: &mut Env) {
    let found: Vec<(String, Option<Box<CtorInfo>>)> = env
        .types
        .iter()
        .filter_map(|(name, info)| match info {
            TypeInfo::Data(d) => {
                let c = d.generate_via.as_ref().and_then(|f| {
                    let s = env.globals.get(f)?;
                    via_ctor(d, f, s).map(Box::new)
                });
                (c.is_some() || d.via_ctor.is_some()).then(|| (name.clone(), c))
            }
            TypeInfo::Builtin { .. } => None,
        })
        .collect();
    for (name, c) in found {
        if let Some(TypeInfo::Data(d)) = env.types.get_mut(&name) {
            d.via_ctor = c;
        }
    }
}

/// `(T a b)` with the type's own parameter names, or `T` without parameters.
fn head_text(d: &DataInfo) -> String {
    if d.params.is_empty() {
        d.name.clone()
    } else {
        format!("({} {})", d.name, d.params.join(" "))
    }
}

/// "for every a b", or nothing without parameters.
fn for_every(d: &DataInfo) -> String {
    if d.params.is_empty() {
        String::new()
    } else {
        format!(" for every {}", d.params.join(" "))
    }
}

/// A scheme's type without its `forall`, for messages.
fn scheme_text(s: &Scheme) -> String {
    match s.to_surface() {
        SType::Forall(_, body) => type_text(&body),
        t => type_text(&t),
    }
}

/// Where the definition may live, for hints.
fn home_text(t: &str) -> String {
    let ns = namespace_of(t);
    let internal = qualify(ns, "internal");
    if ns.is_empty() {
        format!("the root namespace or under `{internal}`")
    } else {
        format!("`{ns}` or under `{internal}`")
    }
}

/// The diagnostics for `d`'s options in `env` (A1, A2), each at `at(option)`: the type's
/// option, or the via definition when only it is in the batch.
pub fn check_via(env: &Env, d: &DataInfo, at: &dyn Fn(&str) -> AstPath) -> Vec<Diagnostic> {
    let mut errs = Vec::new();
    if let Some(f) = &d.generate_via
        && let Some((why, hint)) = generate_problem(env, d, f)
    {
        let required = format!(
            "`{f}` is `{t}`'s generate-via, so its type must be (-> R {h}){every}, with R a type properties can generate and no effects",
            t = d.name,
            h = head_text(d),
            every = for_every(d),
        );
        errs.push(
            Diagnostic::new("type.bad_generate_via", format!("{required}; {why}"))
                .at_path(&at("generate-via"))
                .hint(hint),
        );
    }
    if let Some(g) = &d.canonical_via
        && let Some((why, hint)) = canonical_problem(env, d, g)
    {
        let required = format!(
            "`{g}` is `{t}`'s canonical-via, so its type must be (-> {h} C){every}, with C a type that holds no function and no `{t}`, and no effects",
            t = d.name,
            h = head_text(d),
            every = for_every(d),
        );
        errs.push(
            Diagnostic::new("type.bad_canonical_via", format!("{required}; {why}"))
                .at_path(&at("canonical-via"))
                .hint(hint),
        );
    }
    errs
}

/// What is wrong with `f` as `d`'s generate-via, and the hint: `None` when nothing is.
fn generate_problem(env: &Env, d: &DataInfo, f: &str) -> Option<(String, String)> {
    let t = &d.name;
    let Some(s) = env.globals.get(f) else {
        return Some((
            format!("no definition is named `{f}`"),
            format!(
                "define `{f}` in {} as a function from the representation to `{t}`, or name an existing one",
                home_text(t)
            ),
        ));
    };
    if !via_home(t, f) {
        return Some((
            format!("`{f}` is defined outside `{t}`'s namespace"),
            format!(
                "move `{f}` to {}, or name a definition that lives there",
                home_text(t)
            ),
        ));
    }
    let actual = format!("it is {}", scheme_text(s));
    if d.row_params.contains(&true) {
        return Some((
            format!("`{t}` has row parameters, and generation cannot build those"),
            format!("remove `(generate-via {f})` from `{t}`"),
        ));
    }
    let shape = || {
        Some((
            actual.clone(),
            format!(
                "change `{f}` to take one argument, the representation, and return {}{}, or name another function",
                head_text(d),
                for_every(d)
            ),
        ))
    };
    let Ty::Fun(arg, row, res) = &s.ty else {
        return shape();
    };
    let Ty::Con(n, args) = res.as_ref() else {
        return shape();
    };
    if n != t || !distinct_gens(args, d.params.len()) {
        return shape();
    }
    let mut res_gens = BTreeSet::new();
    gens_of(res, &mut res_gens);
    let mut arg_gens = BTreeSet::new();
    gens_of(arg, &mut arg_gens);
    if !arg_gens.is_subset(&res_gens) {
        return shape();
    }
    if !pure_row(row) {
        return Some((
            format!("{actual}, which has effects"),
            format!(
                "make `{f}` pure: it may not do io, fault (`/`, `%`, `panic`) or loop, unless it is assume-total"
            ),
        ));
    }
    if mentions_type(env, arg, t) {
        return Some((
            format!("{actual}, whose argument can hold a `{t}`"),
            format!(
                "make `{f}` build `{t}` from a representation that holds no `{t}`, such as a list of its parts"
            ),
        ));
    }
    if let Err((_, why)) = generatable(env, &[(**arg).clone()]) {
        return Some((
            format!("{actual}, and its argument cannot be generated: {why}"),
            format!("make `{f}` take a representation properties can generate"),
        ));
    }
    None
}

/// What is wrong with `g` as `d`'s canonical-via, and the hint: `None` when nothing is.
fn canonical_problem(env: &Env, d: &DataInfo, g: &str) -> Option<(String, String)> {
    let t = &d.name;
    let Some(s) = env.globals.get(g) else {
        return Some((
            format!("no definition is named `{g}`"),
            format!(
                "define `{g}` in {} as a function from `{t}` to its canonical form, or name an existing one",
                home_text(t)
            ),
        ));
    };
    if !via_home(t, g) {
        return Some((
            format!("`{g}` is defined outside `{t}`'s namespace"),
            format!(
                "move `{g}` to {}, or name a definition that lives there",
                home_text(t)
            ),
        ));
    }
    let actual = format!("it is {}", scheme_text(s));
    let shape = || {
        Some((
            actual.clone(),
            format!(
                "change `{g}` to take {}{} and return its canonical form, or name another function",
                head_text(d),
                for_every(d)
            ),
        ))
    };
    let Ty::Fun(arg, row, res) = &s.ty else {
        return shape();
    };
    match arg.as_ref() {
        Ty::Con(n, args) if n == t && distinct_gens(args, d.params.len()) => {}
        _ => return shape(),
    }
    if !pure_row(row) {
        return Some((
            format!("{actual}, which has effects"),
            format!(
                "make `{g}` pure: it may not do io, fault (`/`, `%`, `panic`) or loop, unless it is assume-total"
            ),
        ));
    }
    if !holds_no_function(env, res) {
        return Some((
            format!("{actual}, whose result can hold a function"),
            format!(
                "make `{g}` return a value without functions, such as a sorted list of `{t}`'s parts"
            ),
        ));
    }
    if mentions_type(env, res, t) {
        return Some((
            format!("{actual}, whose result can hold a `{t}`"),
            format!(
                "make `{g}` return a representation that holds no `{t}`, such as a sorted list of its parts"
            ),
        ));
    }
    None
}
