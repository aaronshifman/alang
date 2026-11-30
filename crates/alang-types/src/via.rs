//! The data options' checks (L1): what `generate-via` and `canonical-via` may name, and the
//! pseudo-constructor generation uses (A1, A2).

use std::collections::BTreeSet;

use alang_syntax::Type as SType;
use alang_syntax::{AstPath, Diagnostic, namespace_of, qualify};

use crate::env::{CtorInfo, DataInfo, Env, TypeInfo};
use crate::print::type_text;
use crate::property::generatable;
use crate::ty::{Scheme, Tvs, Ty};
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

/// The canonical-via types whose views lead from `t` back to `name`, in the order they are
/// followed, or `None`. Comparing a value of a canonical type compares its view, so a data type
/// in `t` with a canonical-via is followed into its canonical function's result instead of its
/// fields, which are never walked at run time; a type without one is followed into its fields
/// (as `mentions_type` does). A view that reaches `name` again makes the canonical calls run
/// one after another forever. Only views that go through at least one other canonical type
/// count; reaching `name` through fields alone is `mentions_type`'s.
fn canonical_cycle(env: &Env, t: &Ty, name: &str) -> Option<Vec<String>> {
    fn walk(
        env: &Env,
        t: &Ty,
        name: &str,
        path: &mut Vec<String>,
        seen: &mut BTreeSet<String>,
    ) -> bool {
        match t {
            Ty::Con(n, args) => {
                if n == name {
                    return !path.is_empty();
                }
                if args.iter().any(|a| walk(env, a, name, path, seen)) {
                    return true;
                }
                let Some(d) = env.data(n) else { return false };
                if !seen.insert(n.clone()) {
                    return false;
                }
                let view = ViaRole::Canonical
                    .function_for(d, n)
                    .and_then(|g| env.globals.get(&g))
                    .and_then(|s| match &s.ty {
                        Ty::Fun(_, _, r) => Some(r.as_ref().clone()),
                        _ => None,
                    });
                let Some(view) = view else {
                    return d
                        .ctors
                        .iter()
                        .any(|c| c.fields.iter().any(|f| walk(env, f, name, path, seen)));
                };
                path.push(n.clone());
                if walk(env, &view, name, path, seen) {
                    return true;
                }
                path.pop();
                false
            }
            Ty::Fun(a, _, r) => walk(env, a, name, path, seen) || walk(env, r, name, path, seen),
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => false,
        }
    }
    let mut path = Vec::new();
    walk(env, t, name, &mut path, &mut BTreeSet::new()).then_some(path)
}

/// Whether eq, compare, hash and show can walk `t`: no function, looking through data types
/// (with their parameters first-order) and refusing identity-only built-ins, as the use-site
/// check does. A type with its own canonical-via counts even if it holds a function: it is
/// walked through its own canonical view, which is checked the same way.
fn structural(env: &Env, t: &Ty) -> bool {
    match t {
        Ty::Fun(..) => false,
        Ty::Con(n, xs) => env.con_structural(n) && xs.iter().all(|x| structural(env, x)),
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

/// Which of a type's via options is meant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ViaRole {
    /// `(generate-via f)`.
    Generate,
    /// `(canonical-via g)`.
    Canonical,
}

impl ViaRole {
    pub const ALL: [ViaRole; 2] = [ViaRole::Generate, ViaRole::Canonical];

    /// The option's keyword, which is also its path segment under the type.
    pub fn option(self) -> &'static str {
        match self {
            ViaRole::Generate => "generate-via",
            ViaRole::Canonical => "canonical-via",
        }
    }

    /// The full name of the definition `d` names for this option, if any.
    pub fn function(self, d: &DataInfo) -> Option<&str> {
        match self {
            ViaRole::Generate => d.generate_via.as_deref(),
            ViaRole::Canonical => d.canonical_via.as_deref(),
        }
    }

    /// The full name of this option's definition for the type known as `key`, which is `d`'s
    /// canonical name or an alias of it (a twin, A1.5). The option names its function relative
    /// to the type's namespace, so an alias's function is that name in the alias's namespace.
    pub fn function_for(self, d: &DataInfo, key: &str) -> Option<String> {
        let f = self.function(d)?;
        if key == d.name {
            return Some(f.to_string());
        }
        let ns = namespace_of(&d.name);
        let rel = if ns.is_empty() {
            Some(f)
        } else {
            f.strip_prefix(ns).and_then(|r| r.strip_prefix('.'))
        };
        // A function outside the canonical type's namespace has no relative name.
        Some(rel.map_or_else(|| f.to_string(), |r| qualify(namespace_of(key), r)))
    }

    /// The refusal code for this option.
    pub fn code(self) -> &'static str {
        match self {
            ViaRole::Generate => "type.bad_generate_via",
            ViaRole::Canonical => "type.bad_canonical_via",
        }
    }

    /// The type the function must have, for messages. The type is written by its canonical
    /// name, so a twin's message says the two are one type.
    fn required(self, d: &DataInfo, key: &str, f: &str) -> String {
        let (t, h) = (key, head_text(d));
        let every = if key == d.name {
            for_every(d)
        } else {
            format!(
                "{} (`{key}` is the same type as `{}`)",
                for_every(d),
                d.name
            )
        };
        match self {
            ViaRole::Generate => format!(
                "`{f}` is `{t}`'s generate-via, so its type must be (-> R {h}){every}, where R is a type properties can generate, and `{f}` has no effects"
            ),
            ViaRole::Canonical => format!(
                "`{f}` is `{t}`'s canonical-via, so its type must be (-> {h} C){every}, where C holds no function (except inside a type with its own canonical-via) and no `{t}`, and `{f}` has no effects"
            ),
        }
    }
}

/// The diagnostics for both options of the type known as `key` (`d`'s canonical name or an
/// alias of it) in `env` (A1, A2), each at `at(role)`; when both are fine, whether they pair
/// up (`check_round_trip`, at `at(Canonical)`).
pub fn check_via(
    env: &Env,
    d: &DataInfo,
    key: &str,
    at: &dyn Fn(ViaRole) -> AstPath,
) -> Vec<Diagnostic> {
    let errs: Vec<Diagnostic> = ViaRole::ALL
        .into_iter()
        .filter_map(|r| check_via_role(env, d, key, r, &at(r)))
        .collect();
    if !errs.is_empty() {
        return errs;
    }
    check_round_trip(env, d, key, &at(ViaRole::Canonical))
        .into_iter()
        .collect()
}

/// `s`'s type `ty`, printed with `s`'s variable names.
fn part_text(s: &Scheme, ty: &Ty) -> String {
    scheme_text(&Scheme {
        vars: s.vars.clone(),
        rows: s.rows,
        task_rows: vec![],
        ty: ty.clone(),
    })
}

/// `type.bad_canonical_via` at `at` when the type known as `key` has both options and g's
/// result C is not f's argument R at the same type arguments: the round-trip law
/// `(eq (f (g v)) v)` (A8) would not check. `None` when it lines up, or when either function
/// is missing or not a one-argument function (each option's own check reports that).
pub fn check_round_trip(env: &Env, d: &DataInfo, key: &str, at: &AstPath) -> Option<Diagnostic> {
    let f = ViaRole::Generate.function_for(d, key)?;
    let g = ViaRole::Canonical.function_for(d, key)?;
    let (sf, sg) = (env.globals.get(&f)?, env.globals.get(&g)?);
    let (Ty::Fun(r, _, _), Ty::Fun(_, _, c)) = (&sf.ty, &sg.ty) else {
        return None;
    };
    let mut tvs = Tvs::new();
    let (fi, _) = tvs.instantiate(sf, 1);
    let (gi, _) = tvs.instantiate(sg, 1);
    let (Ty::Fun(ri, _, t_outi), Ty::Fun(t_ini, _, ci)) = (&fi, &gi) else {
        return None;
    };
    // Both are `key`'s type at distinct parameters, so this lines the parameters up.
    tvs.unify(env, t_outi, t_ini).ok()?;
    if tvs.unify(env, ci, ri).is_ok() {
        return None;
    }
    let (rt, ct) = (part_text(sf, r), part_text(sg, c));
    Some(
        Diagnostic::new(
            ViaRole::Canonical.code(),
            format!(
                "`{g}` is `{key}`'s canonical-via and `{key}` has generate-via `{f}`, so its result must be `{f}`'s argument type {rt}; it is {ct}"
            ),
        )
        .at_path(at)
        .hint(format!(
            "make `{g}` return {rt}, the representation `{f}` builds `{key}` from, or make `{f}` take {ct}: `{key}`'s round-trip law checks (eq ({f} ({g} v)) v)"
        )),
    )
}

/// The diagnostic for one option of the type known as `key`, at `at`, or `None` when it is fine
/// (or absent). Its function is `role.function_for(d, key)`, and must live in `key`'s home.
pub fn check_via_role(
    env: &Env,
    d: &DataInfo,
    key: &str,
    role: ViaRole,
    at: &AstPath,
) -> Option<Diagnostic> {
    let f = role.function_for(d, key)?;
    let f = f.as_str();
    let (why, hint) = common_problem(env, d, key, f, role).or_else(|| {
        let s = &env.globals[f];
        match role {
            ViaRole::Generate => generate_problem(env, d, f, s),
            ViaRole::Canonical => canonical_problem(env, d, f, s),
        }
    })?;
    Some(
        Diagnostic::new(role.code(), format!("{}; {why}", role.required(d, key, f)))
            .at_path(at)
            .hint(hint),
    )
}

/// The problems both options share: a missing definition, one outside the type's home, and a
/// type with row parameters. The home is `key`'s: the name the type is known by here.
fn common_problem(
    env: &Env,
    d: &DataInfo,
    key: &str,
    f: &str,
    role: ViaRole,
) -> Option<(String, String)> {
    let t = key;
    if !env.globals.contains_key(f) {
        let what = match role {
            ViaRole::Generate => format!("a function from the representation to `{t}`"),
            ViaRole::Canonical => format!("a function from `{t}` to its canonical form"),
        };
        // A name that resolves to nothing stays as written; a bare one stands for the
        // definition in the type's namespace.
        let full = if namespace_of(f).is_empty() {
            qualify(namespace_of(t), f)
        } else {
            f.to_string()
        };
        return Some((
            format!("no definition is named `{f}`"),
            format!(
                "define `{full}` in {} as {what}, or name an existing one",
                home_text(t)
            ),
        ));
    }
    if !via_home(t, f) {
        return Some((
            format!("`{f}` is defined outside `{t}`'s namespace"),
            format!(
                "move `{f}` to {}, or name a definition that lives there",
                home_text(t)
            ),
        ));
    }
    if d.row_params.contains(&true) {
        return Some((
            format!(
                "`{t}` has row parameters, which {} does not support",
                role.option()
            ),
            format!("remove `({} {f})` from `{t}`", role.option()),
        ));
    }
    None
}

/// The refusal for a via function whose arrow has effects.
fn effects_problem(f: &str, actual: &str) -> (String, String) {
    (
        format!("{actual}, which has effects"),
        format!(
            "make `{f}` pure: it may not do io or fault (`/`, `%`, `panic`), and may loop only if it is assume-total"
        ),
    )
}

/// What is wrong with `f` (defined, at home) as `d`'s generate-via, and the hint.
fn generate_problem(env: &Env, d: &DataInfo, f: &str, s: &Scheme) -> Option<(String, String)> {
    let t = &d.name;
    let actual = format!("it is {}", scheme_text(s));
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
        return Some(effects_problem(f, &actual));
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

/// What is wrong with `g` (defined, at home) as `d`'s canonical-via, and the hint.
fn canonical_problem(env: &Env, d: &DataInfo, g: &str, s: &Scheme) -> Option<(String, String)> {
    let t = &d.name;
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
        return Some(effects_problem(g, &actual));
    }
    if !structural(env, res) {
        return Some((
            format!(
                "{actual}, whose result can hold a function or a value eq cannot compare (Chan, Mutex, Task, Conn, ...)"
            ),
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
    if let Some(via) = canonical_cycle(env, res, t) {
        let through = via
            .iter()
            .map(|n| format!("`{n}`'s"))
            .collect::<Vec<_>>()
            .join(", then ");
        return Some((
            format!(
                "{actual}, and `{t}`'s canonical view reaches `{t}` again through {through} canonical-via, so eq, compare, hash and show would call the canonical functions forever"
            ),
            format!(
                "make `{g}` return a view built from `{t}`'s parts that does not lead back to `{t}`, or change the canonical-via of `{}` so its view holds no `{t}`",
                via[0]
            ),
        ));
    }
    None
}
