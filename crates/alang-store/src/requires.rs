//! `requires` rows (V6): spec rows with their own tag, the calling convention that decides
//! which properties they filter, and the guard those properties are hashed with (A1, A3, A4).
//!
//! A requires row `target/RNAME` is a `Kind::Spec` row like a property, but its group bytes
//! start with [`REQUIRES_TAG`] and it takes no implementation parameter: its `(fn (x…) COND)` is
//! checked as a definition annotated `ANN`, the spec's type with its result replaced by
//! `(! [] Bool)` (`requires_def`).

use std::collections::HashSet;

use alang_syntax::{DefDecl, EffLabel, EffRow, Expr, Lit, Type as SType};
use rusqlite::{Connection, OptionalExtension, params};

use crate::db::{DbResult, Kind, MemberRef, internal};
use crate::hash::Hash;
use crate::hir::{HCore, HDef, HTy, TermRef, TyRef, pattern_binders};

pub(crate) const REQUIRES_TAG: &[u8] = b"alang-requires\0";

/// The names of every current spec row that is a requires row (A1): one query.
pub(crate) fn requires_rows(conn: &Connection) -> DbResult<HashSet<String>> {
    let mut stmt = conn
        .prepare_cached(
            "SELECT n.name FROM names n JOIN groups g ON g.hash = n.hash \
             WHERE n.kind = ?1 AND substr(g.bytes, 1, ?2) = ?3",
        )
        .map_err(internal)?;
    let rows = stmt
        .query_map(
            params![Kind::Spec.as_str(), REQUIRES_TAG.len() as i64, REQUIRES_TAG],
            |r| r.get::<_, String>(0),
        )
        .map_err(internal)?;
    rows.collect::<Result<_, _>>().map_err(internal)
}

/// What a spec's type gives its requires rows (A1): how many inputs they take (the argument count
/// of the type's outermost arrow) and the annotation `ANN` they are checked at.
pub(crate) struct RequiresShape {
    pub arity: usize,
    /// The spec type with its outermost arrow's result replaced by `(! [] Bool)`, under the
    /// spec's `forall` less the variables only that result used.
    pub ann: SType,
}

/// Whether type variable or row variable `v` occurs free in `ty`.
fn mentions(ty: &SType, v: &str) -> bool {
    let row = |r: &EffRow| {
        r.tail.as_deref() == Some(v)
            || r.labels.iter().any(|l| match l {
                EffLabel::Builtin(_) => false,
                EffLabel::User(_, ts) => ts.iter().any(|t| mentions(t, v)),
            })
    };
    match ty {
        SType::Var(n) => n == v,
        SType::Con(_, ts) => ts.iter().any(|t| mentions(t, v)),
        SType::Fun(args, r) => args.iter().any(|t| mentions(t, v)) || mentions(r, v),
        SType::Forall(vs, b) => !vs.iter().any(|n| n == v) && mentions(b, v),
        SType::Eff(r, t) => row(r) || mentions(t, v),
        SType::Row(r) => row(r),
    }
}

/// The shape of `ty`'s requires rows, or `None` when `ty` is not a function type. A variable
/// only the result used (`e` in `(forall (e) (-> Int (Handler e)))`) is dropped: the row's
/// annotation would declare it unused.
pub(crate) fn requires_shape(ty: &SType) -> Option<RequiresShape> {
    fn arrow(ty: &SType, vars: &mut Vec<String>) -> Option<Vec<SType>> {
        match ty {
            SType::Forall(vs, b) => {
                vars.extend(vs.iter().cloned());
                arrow(b, vars)
            }
            SType::Fun(args, _) => Some(args.clone()),
            _ => None,
        }
    }
    let mut vars = Vec::new();
    let args = arrow(ty, &mut vars)?;
    vars.retain(|v| args.iter().any(|t| mentions(t, v)));
    let arity = args.len();
    let fun = SType::Fun(
        args,
        Box::new(SType::Eff(
            EffRow {
                labels: vec![],
                tail: None,
            },
            Box::new(SType::Con("Bool".into(), vec![])),
        )),
    );
    let ann = if vars.is_empty() {
        fun
    } else {
        SType::Forall(vars, Box::new(fun))
    };
    Some(RequiresShape { arity, ann })
}

/// What the definition a requires row is checked as is named after the row's name: `#` cannot
/// be written in a name, so the body can never refer to it (a self-reference is an unknown
/// variable, as in a property) and no hint suggests it.
const CHECKED_SUFFIX: &str = "#requires";

/// The name of the definition the requires row `row` (`target/RNAME`) is checked as.
pub(crate) fn checked_name(row: &str) -> String {
    format!("{row}{CHECKED_SUFFIX}")
}

/// The definition the requires row `row` is checked as (A1): its body annotated with `ANN`,
/// under an unwritable name (`checked_name`). A definition rather than `(the ANN BODY)`, because
/// a polymorphic spec's `ANN` has a `forall`, which only a definition's type may have.
pub(crate) fn requires_def(row: &str, ann: SType, body: &Expr) -> DefDecl {
    DefDecl {
        name: checked_name(row),
        ann: Some(ann),
        body: body.clone(),
    }
}

/// Whether the group `hash` is a requires row's (its bytes start with [`REQUIRES_TAG`]).
pub(crate) fn is_requires_group(conn: &Connection, hash: &Hash) -> DbResult<bool> {
    let mut stmt = conn
        .prepare_cached("SELECT substr(bytes, 1, ?2) = ?3 FROM groups WHERE hash = ?1")
        .map_err(internal)?;
    let found = stmt
        .query_row(
            params![&hash.0[..], REQUIRES_TAG.len() as i64, REQUIRES_TAG],
            |r| r.get::<_, bool>(0),
        )
        .optional()
        .map_err(internal)?;
    Ok(found.unwrap_or(false))
}

/// A spec property's leading binders `(fn (self) (let ((self …)) (fn (x₁ … x_k) BODY)))`: `k`
/// and `BODY`, or `None` when `body` is not shaped as `with_self` makes it.
fn inputs(body: &HCore) -> Option<(usize, &HCore)> {
    let HCore::Lam { body, .. } = body else {
        return None;
    };
    let HCore::Let { value, body, .. } = &**body else {
        return None;
    };
    if !matches!(**value, HCore::Var { index: 0, .. }) {
        return None;
    }
    let mut k = 0;
    let mut e = &**body;
    while let HCore::Lam { body, .. } = e {
        k += 1;
        e = body;
    }
    Some((k, e))
}

/// `e` as an application spine: its head and arguments, in order.
fn spine(mut e: &HCore) -> (&HCore, Vec<&HCore>) {
    let mut args = Vec::new();
    while let HCore::App(f, a) = e {
        args.push(&**a);
        e = f;
    }
    args.reverse();
    (e, args)
}

/// Whether the hashed spec property `def` meets the calling convention for a spec of arity `n`
/// (A4): with inputs `x₁ … x_k` (k ≥ n), its body contains a call of its subject on exactly
/// `x₁ … xₙ`, in order. A spec of arity 0 has no inputs to filter, so never.
pub fn calls_subject_on_inputs(def: &HDef, n: usize) -> bool {
    let Some((k, body)) = inputs(&def.body) else {
        return false;
    };
    if n == 0 || k < n {
        return false;
    }
    let var = |e: &HCore, i: usize| matches!(e, HCore::Var { index, .. } if *index as usize == i);
    // (node, binders introduced inside BODY above it)
    let mut stack = vec![(body, 0usize)];
    while let Some((e, d)) = stack.pop() {
        match e {
            HCore::App(f, a) => {
                let (head, args) = spine(e);
                if var(head, k + d)
                    && args.len() == n
                    && args
                        .iter()
                        .enumerate()
                        .all(|(i, a)| var(a, k + d - (i + 1)))
                {
                    return true;
                }
                stack.push((f, d));
                stack.push((a, d));
            }
            HCore::Lam { body, .. } => stack.push((body, d + 1)),
            HCore::Let { value, body, .. } => {
                stack.push((value, d));
                stack.push((body, d + 1));
            }
            HCore::LetRec { binds, body } => {
                let d = d + binds.len();
                stack.extend(binds.iter().map(|b| (&b.value, d)));
                stack.push((body, d));
            }
            HCore::If(a, b, c) => stack.extend([(&**a, d), (&**b, d), (&**c, d)]),
            HCore::Match { scrut, arms, .. } => {
                stack.push((scrut, d));
                for (p, b) in arms {
                    stack.push((b, d + pattern_binders(p) as usize));
                }
            }
            HCore::Ctor { args, .. } => stack.extend(args.iter().map(|a| (a, d))),
            HCore::Quote(b) | HCore::Splice(b) => stack.push((b, d)),
            // Clauses and the return clause are lambda chains, which count their own binders.
            HCore::Handle {
                body, clauses, ret, ..
            } => {
                stack.push((body, d));
                stack.extend(clauses.iter().map(|c| (c, d)));
                stack.extend(ret.as_deref().map(|r| (r, d)));
            }
            HCore::Lit(_)
            | HCore::Var { .. }
            | HCore::Ref { .. }
            | HCore::Builtin { .. }
            | HCore::Op { .. }
            | HCore::Hole { .. } => {}
        }
    }
    false
}

/// `R x₁ … xₙ` at the property's BODY, where `x_i` is `Var(k - i)`; `R` instantiated at `Int`
/// for each of its `vars` scheme variables (as the checker's harness references a member).
fn guard_call(r: MemberRef, vars: usize, n: usize, k: usize) -> HCore {
    let int = HTy::Con(TyRef::Builtin("Int".into()), vec![]);
    let mut e = HCore::Ref {
        target: TermRef::Def {
            group: r.hash,
            index: r.idx,
        },
        inst: vec![int; vars],
    };
    for i in 1..=n {
        e = HCore::App(
            Box::new(e),
            Box::new(HCore::Var {
                index: (k - i) as u32,
                inst: vec![],
            }),
        );
    }
    e
}

/// The preorder index of a spec property's BODY, below `k` input lambdas: after the self
/// lambda, the annotation `let` and its value (`Var 0`), and the input lambdas.
fn body_index(k: usize) -> usize {
    k + 3
}

/// A spec property's BODY (see `inputs`), below its `k` input lambdas, mutably. `None` when
/// `body` is not shaped so.
fn body_mut(body: &mut HCore, k: usize) -> Option<&mut HCore> {
    // The self lambda, the annotation let, then the k input lambdas.
    let mut e = body;
    for _ in 0..k + 2 {
        e = match e {
            HCore::Lam { body, .. } | HCore::Let { body, .. } => body,
            _ => return None,
        };
    }
    Some(e)
}

/// The hashed property `def` guarded by its spec's requires rows `reqs` (A3): `BODY` becomes
/// `(if C BODY true)`, `C` being `(R₁ x…)` for one row and `(if (R₁ x…) (if (R₂ x…) … false)
/// false)` for several. `reqs` are the rows' members, in name order, with their schemes'
/// variable counts. `def` must meet the calling convention (`calls_subject_on_inputs`).
pub(crate) fn guard(mut def: HDef, reqs: &[(MemberRef, usize)], n: usize) -> HDef {
    let Some((k, _)) = inputs(&def.body) else {
        return def;
    };
    let Some((last, init)) = reqs.split_last() else {
        return def;
    };
    let mut cond = guard_call(last.0, last.1, n, k);
    for (r, vars) in init.iter().rev() {
        cond = HCore::If(
            Box::new(guard_call(*r, *vars, n, k)),
            Box::new(cond),
            Box::new(HCore::Lit(Lit::Bool(false))),
        );
    }
    if let Some(e) = body_mut(&mut def.body, k) {
        let body = std::mem::replace(e, HCore::Lit(Lit::Unit));
        *e = HCore::If(
            Box::new(cond),
            Box::new(body),
            Box::new(HCore::Lit(Lit::Bool(true))),
        );
    }
    def
}

/// `guard_condition` with a lookup that cannot fail.
pub fn is_guard_condition(cond: &HCore, is_requires: &dyn Fn(&Hash) -> bool) -> bool {
    let infallible = |h: &Hash| Ok::<bool, std::convert::Infallible>(is_requires(h));
    match guard_condition(cond, &infallible) {
        Ok(b) => b,
        Err(never) => match never {},
    }
}

/// Whether `cond` is a guard's condition (A3): a call of a requires row's member, or `(if
/// CALL COND false)`. Requires rows cannot be named in source, so a property's own code never
/// looks like one.
fn guard_condition<E>(
    cond: &HCore,
    is_requires: &dyn Fn(&Hash) -> Result<bool, E>,
) -> Result<bool, E> {
    match cond {
        HCore::If(a, b, c) if matches!(**c, HCore::Lit(Lit::Bool(false))) => {
            Ok(guard_condition(a, is_requires)? && guard_condition(b, is_requires)?)
        }
        e => match spine(e).0 {
            HCore::Ref {
                target: TermRef::Def { group, .. },
                ..
            } => is_requires(group),
            _ => Ok(false),
        },
    }
}

/// A guarded property's guard (A3), as `guard` builds it.
pub(crate) struct Guard<'a> {
    /// The number of input lambdas (`k`).
    pub inputs: usize,
    /// The condition.
    pub cond: &'a HCore,
    /// The unguarded BODY.
    pub body: &'a HCore,
}

impl Guard<'_> {
    /// The preorder index of the guard's `if`, which is where BODY is in the unguarded
    /// property.
    pub fn body_index(&self) -> usize {
        body_index(self.inputs)
    }

    /// `def` (the property this guard is of) without it: the property as the user wrote it.
    pub fn unguarded(&self, def: &HDef) -> HDef {
        let mut out = def.clone();
        if let Some(e) = body_mut(&mut out.body, self.inputs) {
            *e = self.body.clone();
        }
        out
    }
}

/// The guard of the hashed spec property `def`, if it has one; `is_requires` tells a requires
/// row's group.
pub(crate) fn guard_of<'a, E>(
    def: &'a HDef,
    is_requires: &dyn Fn(&Hash) -> Result<bool, E>,
) -> Result<Option<Guard<'a>>, E> {
    let Some((k, e)) = inputs(&def.body) else {
        return Ok(None);
    };
    Ok(match e {
        HCore::If(c, body, t)
            if matches!(**t, HCore::Lit(Lit::Bool(true))) && guard_condition(c, is_requires)? =>
        {
            Some(Guard {
                inputs: k,
                cond: c,
                body,
            })
        }
        _ => None,
    })
}
