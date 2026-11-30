//! What properties (specs and laws) need from types: their generated parameters, and which
//! values of a type can be generated. Generation and `generatable` share one analysis, `Sizes`,
//! the minimal height of each instantiated type, so they never disagree.

use std::collections::HashMap;

use crate::env::{CtorInfo, Env};
use crate::print::type_text;
use crate::ty::{Scheme, Tvs, Ty, subst_scheme};
use alang_syntax::Type as SType;

/// The parameter types of a property of type `t`, or `None` if `t` does not end in `Bool`. With
/// `has_self`, the first parameter (a spec's implementation under test) is skipped. Quantified
/// variables must already be replaced; properties default them to `Int`.
pub fn property_params(t: &Ty, has_self: bool) -> Option<Vec<Ty>> {
    let mut cur = t;
    if has_self {
        let Ty::Fun(_, _, r) = cur else { return None };
        cur = r;
    }
    let mut params = Vec::new();
    loop {
        match cur {
            Ty::Con(n, args) if n == "Bool" && args.is_empty() => return Some(params),
            Ty::Fun(a, _, r) => {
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
        Ty::Fun(a, _, r) => Ty::fun(ints(a), ints(r)),
        Ty::Row(..) | Ty::RowGen(_) => Ty::pure_row(),
    }
}

/// The field types of `ctor` when building a value of type `(T args...)`, or `None` if it cannot
/// build that type (a GADT constructor with another index). Variables left open (existentials)
/// are `Int`.
pub fn ctor_fields(env: &Env, ctor: &CtorInfo, args: &[Ty]) -> Option<Vec<Ty>> {
    let mut tvs = Tvs::new();
    let vars: Vec<Ty> = (0..ctor.scheme.vars.len()).map(|_| tvs.fresh(1)).collect();
    let rows: Vec<Ty> = (0..ctor.scheme.rows).map(|_| tvs.fresh_row(1)).collect();
    let result = Ty::Con(
        ctor.type_name.clone(),
        ctor.result
            .iter()
            .map(|r| subst_scheme(r, &vars, &rows))
            .collect(),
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
            .map(|f| ints(&tvs.zonk(&subst_scheme(f, &vars, &rows))))
            .collect(),
    )
}

/// The most instantiated data types one analysis follows. Polymorphic recursion, such as
/// `(Nest a) = (N a (Nest (List a)))`, reaches ever larger types; those past the limit are
/// treated as having no finite value.
const MAX_TYPES: usize = 512;

/// How deeply nested, and how large (in nodes), an instantiated type may be. Polymorphic
/// recursion grows types without bound, either deeper (`(Nest a)` above) or wider:
/// `(P a) = (PL a) | (PN (P (Pair a a)))` doubles in size per unfolding, so a bound on depth
/// alone still admits types (and smallest values) exponentially large in it. Instances past
/// either bound are not followed: they are treated as having no finite value, so no constructor
/// that needs one is ever generated. Both bounds also cap the cost of analysing one instance.
const MAX_TYPE_DEPTH: usize = 32;
const MAX_TYPE_SIZE: usize = 256;

fn type_depth(t: &Ty) -> usize {
    match t {
        Ty::Con(_, args) => 1 + args.iter().map(type_depth).max().unwrap_or(0),
        Ty::Fun(a, _, r) => 1 + type_depth(a).max(type_depth(r)),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => 0,
    }
}

fn type_size(t: &Ty) -> usize {
    match t {
        Ty::Con(_, args) => 1 + args.iter().map(type_size).sum::<usize>(),
        Ty::Fun(a, _, r) => 1 + type_size(a) + type_size(r),
        Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) | Ty::Row(..) | Ty::RowGen(_) => 1,
    }
}

/// Whether the analysis follows the instance `t`.
fn within_bounds(t: &Ty) -> bool {
    type_depth(t) <= MAX_TYPE_DEPTH && type_size(t) <= MAX_TYPE_SIZE
}

/// Which values of some types can be generated: the height of the smallest value of every
/// instantiated data type reachable from the roots, computed once as a least fixed point. A
/// value's height is 1 more than its tallest field; scalars and arrays (the empty array) have
/// height 0; functions, `Ref` and `Code` have no height. Type variables count as `Int`.
///
/// Only the first `MAX_TYPES` instances reached, each within `MAX_TYPE_DEPTH` and
/// `MAX_TYPE_SIZE`, are analysed, so the analysis terminates on every input; any other instance
/// has no height. This one table decides both whether a type can be generated and which constructors
/// generation picks, so the generator never needs an instance the analysis skipped.
pub struct Sizes<'e> {
    env: &'e Env,
    /// Each reachable data type, with the constructors that can build it and their field types.
    ctors: HashMap<Ty, Vec<(&'e CtorInfo, Vec<Ty>)>>,
    /// The height of each reachable data type's smallest value; `None` if it has no finite one.
    heights: HashMap<Ty, Option<u32>>,
}

/// The data types a value of type `t` holds directly, looking through arrays.
fn data_parts(t: &Ty, out: &mut Vec<Ty>) {
    if let Ty::Con(n, args) = t {
        match n.as_str() {
            "Array" => data_parts(&args[0], out),
            "Int" | "Float" | "Bool" | "Char" | "String" | "Bytes" | "Unit" | "Ref" | "Code" => {}
            _ => out.push(t.clone()),
        }
    }
}

impl<'e> Sizes<'e> {
    pub fn new(env: &'e Env, roots: &[Ty]) -> Sizes<'e> {
        let mut ctors: HashMap<Ty, Vec<(&'e CtorInfo, Vec<Ty>)>> = HashMap::new();
        let mut work = Vec::new();
        for r in roots {
            data_parts(&ints(r), &mut work);
        }
        while let Some(t) = work.pop() {
            if ctors.contains_key(&t) || ctors.len() >= MAX_TYPES || !within_bounds(&t) {
                continue;
            }
            let Ty::Con(n, args) = &t else { continue };
            // A type with `generate-via` is built only through its pseudo-constructor, and an
            // opaque one without it, or one whose generate-via is not usable, not at all (A2).
            let fitting: Vec<(&'e CtorInfo, Vec<Ty>)> = match env.data(n) {
                Some(d) => match d.via_ctor.as_deref() {
                    Some(c) => ctor_fields(env, c, args)
                        .map(|fs| (c, fs))
                        .into_iter()
                        .collect(),
                    None if d.opaque || d.generate_via.is_some() => Vec::new(),
                    None => d
                        .ctors
                        .iter()
                        .filter_map(|c| ctor_fields(env, c, args).map(|fs| (c, fs)))
                        .collect(),
                },
                None => Vec::new(),
            };
            for (_, fs) in &fitting {
                for f in fs {
                    data_parts(f, &mut work);
                }
            }
            ctors.insert(t, fitting);
        }
        let mut s = Sizes {
            env,
            heights: ctors.keys().map(|t| (t.clone(), None)).collect(),
            ctors,
        };
        // Each round can only lower heights, and only to values some constructor justifies, so
        // this reaches the least fixed point after at most one round per type.
        loop {
            let mut updates = Vec::new();
            for (t, cs) in &s.ctors {
                let best = cs.iter().filter_map(|(_, fs)| s.ctor_height(fs)).min();
                if let Some(b) = best
                    && s.heights[t].is_none_or(|h| b < h)
                {
                    updates.push((t.clone(), b));
                }
            }
            if updates.is_empty() {
                break;
            }
            for (t, b) in updates {
                s.heights.insert(t, Some(b));
            }
        }
        s
    }
}

impl<'e> Sizes<'e> {
    /// The height of the smallest value of type `t`, or `None` if it has no finite value that
    /// can be generated (or lies past the analysis's limit).
    pub fn height(&self, t: &Ty) -> Option<u32> {
        match t {
            Ty::Var(_) | Ty::Skolem(..) | Ty::Gen(_) => Some(0),
            Ty::Fun(..) | Ty::Row(..) | Ty::RowGen(_) => None,
            Ty::Con(n, _) => match n.as_str() {
                "Int" | "Float" | "Bool" | "Char" | "String" | "Bytes" | "Unit" | "Array" => {
                    Some(0)
                }
                "Ref" | "Code" => None,
                _ => self.heights.get(&ints(t)).copied().flatten(),
            },
        }
    }

    /// The height of the smallest value a constructor with these fields builds.
    fn ctor_height(&self, fields: &[Ty]) -> Option<u32> {
        let mut h = 0;
        for f in fields {
            h = h.max(self.height(f)?);
        }
        Some(h + 1)
    }

    /// Whether `t` has a finite value that can be generated.
    pub fn finite(&self, t: &Ty) -> bool {
        self.height(t).is_some()
    }

    /// The constructors generation may choose for a value of the data type `t`, with their field
    /// types: those that can build it and whose fields all have finite values.
    pub fn usable(&self, t: &Ty) -> Vec<(&'e CtorInfo, Vec<Ty>)> {
        self.ctors
            .get(&ints(t))
            .map(|cs| {
                cs.iter()
                    .filter(|(_, fs)| self.ctor_height(fs).is_some())
                    .cloned()
                    .collect()
            })
            .unwrap_or_default()
    }

    /// Whether every constructor that can build a value of the data type `t` is usable, so
    /// generation and enumeration can reach every shape of its values: false when one has a
    /// field without a finite value that can be generated (a function, say), or when `t` lies
    /// past the analysis's limit.
    pub fn all_usable(&self, t: &Ty) -> bool {
        self.ctors
            .get(&ints(t))
            .is_some_and(|cs| cs.iter().all(|(_, fs)| self.ctor_height(fs).is_some()))
    }

    /// The constructor of `t` with the smallest values, and its field types: what generation and
    /// shrinking use when the size runs out. Its fields' heights are strictly smaller than `t`'s,
    /// so a value built this way is finite. The first such constructor (in declaration order)
    /// wins ties.
    pub fn base(&self, t: &Ty) -> Option<(&'e CtorInfo, Vec<Ty>)> {
        let h = self.height(t)?;
        self.ctors
            .get(&ints(t))?
            .iter()
            .find(|(_, fs)| self.ctor_height(fs) == Some(h))
            .cloned()
    }

    /// Why `t` has no finite value that can be generated.
    fn reason(&self, t: &Ty) -> String {
        let Ty::Con(n, _) = t else {
            return "functions cannot be generated".into();
        };
        if matches!(n.as_str(), "Ref" | "Code") {
            return format!("`{n}` values cannot be generated");
        }
        let Some(d) = self.env.data(n) else {
            return format!("`{n}` values cannot be generated");
        };
        match (&d.via_ctor, &d.generate_via) {
            (Some(c), _) => return self.via_reason(t, c),
            (None, Some(f)) => {
                return format!("`{n}`'s generate-via `{f}` is not a usable definition");
            }
            (None, None) if d.opaque => return format!("`{n}`{NO_GENERATE_VIA}"),
            (None, None) => {}
        }
        if d.ctors.is_empty() {
            return format!("`{n}` has no constructors");
        }
        match self.ctors.get(&ints(t)).map(Vec::as_slice) {
            None => format!("`{n}` grows too large to generate"),
            Some([]) => format!("no constructor of `{n}` builds this instance of it"),
            // One constructor, held back by a field that is not a data type, or one with no
            // constructor to build it (an opaque type without generate-via): say which.
            Some([(_, fs)]) => match fs.iter().find(|f| {
                self.height(f).is_none() && self.ctors.get(&ints(f)).is_none_or(|cs| cs.is_empty())
            }) {
                Some(f) => self.reason(f),
                None => self.recursive(n),
            },
            Some(_) => self.recursive(n),
        }
    }

    /// Why `t`, built only through its generate-via `c`, cannot be generated: `c`'s argument.
    fn via_reason(&self, t: &Ty, c: &CtorInfo) -> String {
        let f = &c.name;
        match self.ctors.get(&ints(t)).map(Vec::as_slice) {
            None => format!("`{}` grows too large to generate", c.type_name),
            Some([(_, fs)]) if fs.len() == 1 => {
                let arg = type_text(&Scheme::mono(fs[0].clone()).to_surface());
                format!(
                    "`{f}`'s argument {arg} cannot be generated: {}",
                    self.reason(&fs[0])
                )
            }
            Some(_) => format!("`{f}` does not build this instance of `{}`", c.type_name),
        }
    }

    fn recursive(&self, n: &str) -> String {
        format!(
            "every constructor of `{n}` needs a value that cannot be generated, or can contain a `{n}`, so generation could not stop"
        )
    }
}

/// How a `generatable` reason ends when an opaque type without generate-via stops generation.
const NO_GENERATE_VIA: &str = " is opaque and declares no generate-via";

/// The way forward when `reason` (from `generatable`) ends on an opaque type without
/// generate-via (L1 A3): declare one, or take the type's fields and build the value inside the
/// property. `None` for any other reason.
pub fn no_generate_via_hint(env: &Env, reason: &str) -> Option<String> {
    let rest = reason.strip_suffix(NO_GENERATE_VIA)?.strip_suffix('`')?;
    let n = &rest[rest.rfind('`')? + 1..];
    let d = env.data(n)?;
    let fields = |c: &CtorInfo| -> Vec<String> {
        c.fields
            .iter()
            .map(|f| {
                let s = Scheme {
                    ty: f.clone(),
                    ..c.scheme.clone()
                };
                match s.to_surface() {
                    SType::Forall(_, body) => type_text(&body),
                    t => type_text(&t),
                }
            })
            .collect()
    };
    let quoted = |xs: Vec<String>| {
        xs.iter()
            .map(|x| format!("`{x}`"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    // Outside the type's namespace its constructors are refused (A9): the value is built
    // through what the namespace defines.
    let ns = alang_syntax::namespace_of(n);
    let api = if ns.is_empty() {
        String::new()
    } else {
        format!(" with its API in `{ns}` (its constructors work only there)")
    };
    let take = match d.ctors.as_slice() {
        [] => String::new(),
        [c] if c.fields.is_empty() => format!(
            ", or build `({})` inside the property{api}, since it has no fields",
            c.name
        ),
        [c] => format!(
            ", or take {} (the fields of `{}`) and build the value inside the property{api}",
            quoted(fields(c)),
            c.name
        ),
        cs => format!(
            ", or take the fields of one of its constructors ({}) and build the value inside the property{api}",
            cs.iter()
                .map(|c| {
                    let mut parts = vec![c.name.clone()];
                    parts.extend(fields(c));
                    format!("`({})`", parts.join(" "))
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
    };
    Some(format!(
        "`{n}`{NO_GENERATE_VIA}: add `(generate-via f)` to it{take}"
    ))
}

/// Whether values of all the `roots` (a property's parameter types) can be generated: `Ok`, or
/// the index of the first root that cannot be and why. The roots are analysed together, in one
/// `Sizes`, exactly as the generator will, so the two always agree.
pub fn generatable(env: &Env, roots: &[Ty]) -> Result<(), (usize, String)> {
    let roots: Vec<Ty> = roots.iter().map(ints).collect();
    let sizes = Sizes::new(env, &roots);
    match roots.iter().position(|r| !sizes.finite(r)) {
        None => Ok(()),
        Some(i) => Err((i, sizes.reason(&roots[i]))),
    }
}
