//! Query construction: the plain query (the negated property over free inputs), structural
//! induction's cases (A19) and the definedness obligations of division and `int->char` sites
//! (A1, V5.1 item 1).

use std::collections::HashSet;
use std::fmt::Write as _;

use crate::encode::{Encoded, Printer, ZERO, symbol};
use crate::mono::{CallSiteId, DataId, FunId, MExpr, MTy, Program, SiteId};
use crate::solver::Query;

/// The input constants `|x0|…`, as the encoder names the property's parameters.
pub fn inputs(e: &Encoded) -> Vec<String> {
    e.param_names(None)
}

/// Declares the inputs, asserts their validity and the negated property: `values` = inputs.
/// `unsat` proves the property; a `sat` model's values are a candidate counterexample.
pub fn plain(e: &Encoded) -> Query {
    let xs = inputs(e);
    let mut script = e.decls.clone();
    for (x, (sort, valid)) in xs.iter().zip(&e.inputs) {
        let _ = writeln!(script, "(declare-const {x} {sort})");
        if let Some(v) = valid {
            let _ = writeln!(script, "(assert ({v} {x}))");
        }
    }
    script.push_str(&negated(e, &xs));
    Query { script, values: xs }
}

/// `(assert (not (|prop| a0 a1 …)))`, or `(assert (not |prop|))` with no `args`, and a newline.
fn negated(e: &Encoded, args: &[String]) -> String {
    if args.is_empty() {
        format!("(assert (not {}))\n", e.entry)
    } else {
        format!("(assert (not ({} {})))\n", e.entry, args.join(" "))
    }
}

/// V5.1 R9: the negated property at the concrete inputs `args` (printed [`MExpr`]s of `e`'s
/// program, one per input): `e.decls` and `(assert (not (|prop| a0 a1 …)))`, no values. `sat`
/// says the encoding calls the property false at exactly those inputs.
pub fn pinned(e: &Encoded, args: &[String]) -> Query {
    Query {
        script: format!("{}{}", e.decls, negated(e, args)),
        values: Vec::new(),
    }
}

/// V5.1 R8: whether `p`'s requires guard ([`Program::guard`]) can hold: [`Encoded::decls`] (the
/// requires rows are inlined functions, so their full definitions), the inputs declared valid
/// as [`plain`] declares them, and `(assert G)`; no values. `unsat` means the guard never
/// holds, so a proof of the property is vacuous. `None` for a property with no guard.
pub fn guard(p: &Program, e: &Encoded) -> Option<Query> {
    let g = p.guard.as_ref()?;
    let mut script = e.decls.clone();
    declare(&mut script, e, None, &p.params);
    let _ = writeln!(script, "(assert {})", e.printer(None).expr(g));
    Some(Query {
        script,
        values: Vec::new(),
    })
}

/// One per obligation site (A1, V5.1 item 1): `unsat` means the site can't divide by zero, or
/// can't pass `int->char` a non-scalar value.
#[derive(Debug, Clone)]
pub struct Obligation {
    /// The site, an index into [`Program::sites`].
    pub site: SiteId,
    /// [`Encoded::opaque_decls`], the body's parameters declared valid, and `(assert Z_s)`;
    /// no values.
    pub query: Query,
}

/// The definedness obligations of `p`'s obligation sites, in site order (A1, V5.1 item 1).
///
/// Site `s` in body `B` (its function's body over that function's parameters `|p0|…`, or the
/// property's over its inputs `|x0|…`, declared free and valid) asks `Z_s(B)`: "evaluating `B`
/// reaches `s` with a zero divisor" (or, at `int->char`, with an Int that is no Unicode
/// scalar value). `Z` is printed with the encoder's own [`Printer`], so its lets and match
/// binders are the encoding's:
/// - `Z_s(e) = false` when `s` is not inside `e`;
/// - `Div(_, s', a, b)`: `Z_s(a) ∨ Z_s(b) ∨ (s' = s ∧ ENC(b) = 0)`;
/// - `IntToChar(s', x)`: `Z_s(x) ∨ (s' = s ∧ ¬(0 ≤ ENC(x) ≤ 0x10FFFF ∧
///   ¬(0xD800 ≤ ENC(x) ≤ 0xDFFF)))`, signed. With it `unsat`, the encoding's 21-bit extract
///   is the scalar value itself, a valid Char;
/// - `Prim`, `Eq`, `Compare`, `Ctor`, `Call`: the disjunction over the operands (a callee's
///   own sites have their own obligations, over its parameters);
/// - `Let(v, body)`: `Z_s(v) ∨ (let ((|lK| ENC(v))) Z_s(body))`;
/// - `If(c, t, f)`: `Z_s(c) ∨ (ite ENC(c) Z_s(t) Z_s(f))`;
/// - `Match(scrut, arms)`: `Z_s(scrut) ∨` A8's chain over `ENC(scrut)` with `Z_s(rhs_i)` for
///   each arm's right-hand side.
///
/// Every operand is evaluated strictly, so a disjunct for an operand is reached whenever its
/// expression is; only `if` and `match` choose, and `Z` follows them. Recursive functions are
/// uninterpreted here ([`Encoded::opaque_decls`]), so the check over-approximates whatever their
/// definitions say. Recursive over the body: run it on a [`crate::STACK`]-sized stack.
pub fn definedness(p: &Program, e: &Encoded) -> Vec<Obligation> {
    (0..p.sites.len())
        // An axiom's divisions are safe (V6 A10): it was proved, and the real callee
        // satisfies it.
        .filter(|&s| !p.sites[s].in_axiom)
        .map(|s| {
            let fun = p.sites[s].fun;
            let (params, body) = body_of(p, fun);
            let mut script = e.opaque_decls.clone();
            declare(&mut script, e, fun, params);
            assume(&mut script, p, e, fun);
            let z = reaches(
                e,
                fun,
                body,
                Target::Site(s),
                &p.sites[s].path,
                &mut |pr, at| match at {
                    // `SiteKind::Div`: the divisor is zero.
                    MExpr::Div(_, _, _, b) => format!("(= {} {ZERO})", pr.expr(b)),
                    // `SiteKind::IntToChar`: the Int is no scalar value.
                    MExpr::IntToChar(_, x) => not_scalar(pr, x),
                    _ => unreachable!("an obligation site is a division or int->char"),
                },
            );
            let _ = writeln!(script, "(assert {z})");
            Obligation {
                site: s,
                query: Query {
                    script,
                    values: Vec::new(),
                },
            }
        })
        .collect()
}

/// V5.1 item 1: "`x` is not a Unicode scalar value" (negative, above 0x10FFFF, or a
/// surrogate), over the 63-bit signed Int, with `x` let-bound when it is no atom.
fn not_scalar(pr: &mut Printer<'_>, x: &MExpr) -> String {
    let mut binds = Vec::new();
    let x = pr.expr(x);
    let v = pr.operand(x, &mut binds);
    let body = format!(
        "(not (and (bvsle {ZERO} {v}) (bvsle {v} (_ bv1114111 63)) \
         (not (and (bvsge {v} (_ bv55296 63)) (bvsle {v} (_ bv57343 63))))))"
    );
    if binds.is_empty() {
        body
    } else {
        format!("(let ({}) {body})", binds.join(" "))
    }
}

/// The precondition query (V6 A12) of requires row `row` (an index into the site's
/// `requires`) at call site `site` of the definition `p` (a [`crate::mono::definition`]):
/// [`Encoded::decls`], its inputs `|x0|…` declared and valid, a constant `|w0|…` per argument
/// of the call, and `(assert V)` with `V` = "evaluating the body reaches the site with the row
/// false": [`definedness`]'s path walk, whose leaf at the site is
/// `(and (not (ROW a₀ …)) (= |w0| a₀) …)`, `aᵢ` the call's arguments. `values` = the inputs,
/// then the `w`s. `sat` is a candidate violation, to be replayed; `unsat` means every call
/// there meets the row.
///
/// A site in a `letrec` member lifted from the definition (LR1, the site's `fun`) is posed over
/// that member's parameters (its captures, then its own), as [`definedness`] poses the
/// member's divisions: for every argument the member accepts, not only those the definition
/// passes, and without the definition's requires rows. `unsat` still means every call there
/// meets the row; a `sat` model is of the member's parameters, not the definition's inputs,
/// so no caller input replays it.
///
/// Full definitions, not [`Encoded::opaque_decls`]: the definition's division sites are safe
/// first (every obligation `unsat`), and a model must be one the interpreter can replay.
/// Recursive over the body: run it on a [`crate::STACK`]-sized stack.
pub fn precondition(p: &Program, e: &Encoded, site: CallSiteId, row: usize) -> Query {
    let call = &p.calls[site];
    let (_, row_fun) = call.requires[row];
    let fun = call.fun;
    let (params, body) = body_of(p, fun);
    let mut script = e.decls.clone();
    declare(&mut script, e, fun, params);
    assume(&mut script, p, e, fun);
    let ws: Vec<String> = (0..call.args.len())
        .map(|i| symbol(&format!("w{i}")))
        .collect();
    for (w, t) in ws.iter().zip(&call.args) {
        let _ = writeln!(script, "(declare-const {w} {})", e.sort(t));
    }
    let v = reaches(
        e,
        fun,
        body,
        Target::Call(site),
        &call.path,
        &mut |pr, at| {
            let args = call_args(at);
            let mut parts = vec![format!(
                "(not {})",
                pr.expr(&MExpr::Call(row_fun, args.to_vec()))
            )];
            for (w, a) in ws.iter().zip(args) {
                parts.push(format!("(= {w} {})", pr.expr(a)));
            }
            format!("(and {})", parts.join(" "))
        },
    );
    let _ = writeln!(script, "(assert {v})");
    let mut values = e.param_names(fun);
    values.extend(ws);
    Query { script, values }
}

/// One per requires row of each of a property's [`Program::obligation_calls`] (V5.1 item 3):
/// `unsat` means every evaluation of the site's body that reaches the call meets the row.
#[derive(Debug, Clone)]
pub struct CallObligation {
    /// The call site, an index into [`Program::calls`].
    pub site: CallSiteId,
    /// The row, an index into the site's `requires`.
    pub row: usize,
    /// [`Encoded::opaque_decls`], the body's parameters declared valid, the rows its body
    /// assumes, and `(assert V)`; no values.
    pub query: Query,
}

/// The call obligations of property `p` (V5.1 item 3, D3), in site then row order: for each
/// call site of an instance whose requires rows its own obligations assume, and each row, `V`
/// = "evaluating the site's body reaches the call with the row false": [`definedness`]'s path
/// walk, whose leaf at the site is `(not (ROW a₀ …))`, `aᵢ` the call's arguments. The body is
/// posed as [`definedness`] poses its own: over its parameters, under its own assumed rows.
///
/// Every call of an assumed instance meets its rows (these obligations), so every invocation
/// does, by induction on evaluation, and its own obligations may assume them (V5.1 item 3).
/// Recursive over the body: run it on a [`crate::STACK`]-sized stack.
pub fn call_obligations(p: &Program, e: &Encoded) -> Vec<CallObligation> {
    let mut out = Vec::new();
    for &site in &p.obligation_calls {
        let call = &p.calls[site];
        // `mono` declines a program with such a call in an axiom's body.
        debug_assert!(!call.in_axiom, "a call obligation in an axiom");
        let fun = call.fun;
        let (params, body) = body_of(p, fun);
        for (row, (_, row_fun)) in call.requires.iter().enumerate() {
            let mut script = e.opaque_decls.clone();
            declare(&mut script, e, fun, params);
            assume(&mut script, p, e, fun);
            let v = reaches(
                e,
                fun,
                body,
                Target::Call(site),
                &call.path,
                &mut |pr, at| {
                    let args = call_args(at).to_vec();
                    format!("(not {})", pr.expr(&MExpr::Call(*row_fun, args)))
                },
            );
            let _ = writeln!(script, "(assert {v})");
            out.push(CallObligation {
                site,
                row,
                query: Query {
                    script,
                    values: Vec::new(),
                },
            });
        }
    }
    out
}

/// The arguments of the call a call site (V6 A12) wraps.
fn call_args(at: &MExpr) -> &[MExpr] {
    let MExpr::Site(_, inner) = at else {
        unreachable!("a call site is a site")
    };
    let MExpr::Call(_, args) = &**inner else {
        unreachable!("a call site wraps a call")
    };
    args
}

/// Body `fun`'s parameter types and expression: a function instance's, or (None) the entry's.
fn body_of(p: &Program, fun: Option<FunId>) -> (&[MTy], &MExpr) {
    match fun {
        Some(f) => (&p.funs[f].params, &p.funs[f].body),
        None => (&p.params, &p.body),
    }
}

/// Asserts each requires row `p` assumes of body `fun` (V6 A18, A19) on its parameters.
fn assume(script: &mut String, p: &Program, e: &Encoded, fun: Option<FunId>) {
    let n = match fun {
        Some(f) => p.funs[f].params.len(),
        None => p.params.len(),
    };
    for (_, row) in p.assumes.iter().filter(|(at, _)| *at == fun) {
        let args = (0..n).rev().map(|i| MExpr::Var(i as u32)).collect();
        let _ = writeln!(
            script,
            "(assert {})",
            e.printer(fun).expr(&MExpr::Call(*row, args))
        );
    }
}

/// Declares `fun`'s parameters (of types `params`) and asserts each one's validity (A10).
fn declare(script: &mut String, e: &Encoded, fun: Option<FunId>, params: &[MTy]) {
    for (x, t) in e.param_names(fun).iter().zip(params) {
        let _ = writeln!(script, "(declare-const {x} {})", e.sort(t));
        if let Some(v) = e.valid(t) {
            let _ = writeln!(script, "(assert ({v} {x}))");
        }
    }
}

/// What a path walk looks for: an obligation site (A1) or a checked call site (V6 A12).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Target {
    Site(SiteId),
    Call(CallSiteId),
}

/// The condition at the target node, printed with the binders in scope there.
type Leaf<'f, 'a> = dyn FnMut(&mut Printer<'a>, &MExpr) -> String + 'f;

/// `R_t(body)`, the path walk shared by [`definedness`] and [`precondition`]: "evaluating
/// `body` (function `fun`'s, or the entry's) reaches `t` with `leaf` true". `path` names the
/// target in the panic for a target missing from its body.
fn reaches<'e>(
    e: &'e Encoded,
    fun: Option<FunId>,
    body: &MExpr,
    t: Target,
    path: &str,
    leaf: &mut Leaf<'_, 'e>,
) -> String {
    let mut inside = HashSet::new();
    assert!(
        contains(body, t, &mut inside),
        "{t:?} ({path}) is not in its body"
    );
    let mut pr = e.printer(fun);
    let mut out = String::new();
    let mut w = Walk {
        t,
        inside: &inside,
        leaf,
    };
    reach(&mut pr, body, &mut w, &mut out);
    out
}

/// Records in `inside` every node of `e` that contains target `t`; returns whether `e` does.
fn contains(e: &MExpr, t: Target, inside: &mut HashSet<*const MExpr>) -> bool {
    let mut any = |xs: &mut dyn Iterator<Item = &MExpr>| {
        // Every child is visited (no short-circuit): a target can't occur twice, but this
        // keeps the record complete whatever mono emits.
        xs.fold(false, |acc, x| contains(x, t, inside) | acc)
    };
    let here = match e {
        MExpr::Int(_) | MExpr::Bool(_) | MExpr::Char(_) | MExpr::Unit | MExpr::Var(_) => false,
        MExpr::Call(_, args) | MExpr::Prim(_, args) | MExpr::Ctor(_, _, args) => {
            any(&mut args.iter())
        }
        MExpr::Div(_, s2, a, b) => any(&mut [&**a, &**b].into_iter()) | (t == Target::Site(*s2)),
        MExpr::IntToChar(s2, x) => any(&mut std::iter::once(&**x)) | (t == Target::Site(*s2)),
        MExpr::Site(c, call) => any(&mut std::iter::once(&**call)) | (t == Target::Call(*c)),
        MExpr::Eq(_, a, b) | MExpr::Compare(_, a, b) | MExpr::Let(_, a, b) => {
            any(&mut [&**a, &**b].into_iter())
        }
        MExpr::If(c, t, f) => any(&mut [&**c, &**t, &**f].into_iter()),
        MExpr::Match(_, scrut, arms) => {
            any(&mut std::iter::once(&**scrut).chain(arms.iter().map(|(_, rhs)| rhs)))
        }
    };
    if here {
        inside.insert(e as *const MExpr);
    }
    here
}

/// `(or …)` of `parts`, `false` when empty.
fn or(parts: Vec<String>) -> String {
    match parts.len() {
        0 => "false".into(),
        1 => parts.into_iter().next().expect("one part"),
        _ => format!("(or {})", parts.join(" ")),
    }
}

/// One path walk's target, the nodes holding it, and the condition at it.
struct Walk<'w, 'f, 'a> {
    t: Target,
    inside: &'w HashSet<*const MExpr>,
    leaf: &'w mut Leaf<'f, 'a>,
}

impl Walk<'_, '_, '_> {
    fn has(&self, x: &MExpr) -> bool {
        self.inside.contains(&(x as *const MExpr))
    }
}

/// `R_t(e)` of each operand in `xs` that holds the target; the others contribute `false`.
fn operands<'a>(
    pr: &mut Printer<'a>,
    xs: &mut dyn Iterator<Item = &MExpr>,
    w: &mut Walk<'_, '_, 'a>,
) -> Vec<String> {
    let mut out = Vec::new();
    for x in xs {
        if w.has(x) {
            let mut o = String::new();
            reach(pr, x, w, &mut o);
            out.push(o);
        }
    }
    out
}

/// `R_t(e)` (see [`definedness`], where it is `Z_s`) into `out`, with `pr` holding `e`'s
/// binders.
fn reach<'a>(pr: &mut Printer<'a>, e: &MExpr, w: &mut Walk<'_, '_, 'a>, out: &mut String) {
    if !w.has(e) {
        out.push_str("false");
        return;
    }
    let text = match e {
        MExpr::Int(_) | MExpr::Bool(_) | MExpr::Char(_) | MExpr::Unit | MExpr::Var(_) => {
            unreachable!("a leaf holds no target")
        }
        MExpr::Call(_, args) | MExpr::Prim(_, args) | MExpr::Ctor(_, _, args) => {
            or(operands(pr, &mut args.iter(), w))
        }
        MExpr::Div(_, s2, a, b) => {
            let mut parts = operands(pr, &mut [&**a, &**b].into_iter(), w);
            if w.t == Target::Site(*s2) {
                parts.push((w.leaf)(pr, e));
            }
            or(parts)
        }
        MExpr::IntToChar(s2, x) => {
            let mut parts = operands(pr, &mut std::iter::once(&**x), w);
            if w.t == Target::Site(*s2) {
                parts.push((w.leaf)(pr, e));
            }
            or(parts)
        }
        MExpr::Site(c, call) => {
            // The call's arguments are evaluated before the call is reached.
            let mut parts = operands(pr, &mut std::iter::once(&**call), w);
            if w.t == Target::Call(*c) {
                parts.push((w.leaf)(pr, e));
            }
            or(parts)
        }
        MExpr::Eq(_, a, b) | MExpr::Compare(_, a, b) => {
            or(operands(pr, &mut [&**a, &**b].into_iter(), w))
        }
        MExpr::Let(_, v, body) => {
            let mut parts = operands(pr, &mut std::iter::once(&**v), w);
            if w.has(body) {
                let mut o = String::new();
                pr.let_in(v, &mut o, &mut |pr, o| reach(pr, body, w, o));
                parts.push(o);
            }
            or(parts)
        }
        MExpr::If(c, t, f) => {
            let mut parts = operands(pr, &mut std::iter::once(&**c), w);
            if w.has(t) || w.has(f) {
                let c = pr.expr(c);
                let mut o = format!("(ite {c} ");
                reach(pr, t, w, &mut o);
                o.push(' ');
                reach(pr, f, w, &mut o);
                o.push(')');
                parts.push(o);
            }
            or(parts)
        }
        MExpr::Match(_, scrut, arms) => {
            let mut parts = operands(pr, &mut std::iter::once(&**scrut), w);
            if arms.iter().any(|(_, rhs)| w.has(rhs)) {
                let mut o = String::new();
                pr.match_chain(scrut, arms, &mut o, &mut |pr, rhs, o| reach(pr, rhs, w, o));
                parts.push(o);
            }
            or(parts)
        }
    };
    out.push_str(&text);
}

/// The most cases nested splitting may make for one induction (A19).
pub const MAX_CASES: usize = 16;

/// Inputs whose type is a data instance in a recursive data SCC, in parameter order (A19).
pub fn candidates(p: &Program, e: &Encoded) -> Vec<usize> {
    (0..p.params.len())
        .filter(|&i| matches!(p.params[i], MTy::Data(d) if e.recursive_scc(d).is_some()))
        .collect()
}

/// One case of an induction (A19).
#[derive(Debug, Clone)]
pub struct Case {
    /// The case's constructor's stored name (the outermost one, when a field is split too).
    pub ctor: String,
    /// The case's shape as a pattern: constructor names, `_` for each field left free, as in
    /// `(If (BoolE _) _ _)` or `(Nil)`. Reasons name the case by it.
    pub label: String,
    /// No hypotheses: no fresh constant has the input's own instance.
    pub base: bool,
    /// The case's queries, tried in order until one is `unsat` (V5.1): each is
    /// [`Encoded::decls`], the other inputs and the fresh fields declared valid, hypotheses, and
    /// the negated property at the case's term; no values (a `sat` is never a counterexample,
    /// spec §5.2). With other inputs, the first has only the ground hypotheses and the second
    /// adds the generalised ones; otherwise there is one query.
    pub queries: Vec<Query>,
}

/// One case per constructor shape of induction on input `i` (A19), each with its queries, in
/// constructor order; empty unless `i` is one of [`candidates`].
///
/// A case is a constructor of input `i`'s instance with fresh constants `|c{n}f{k}|` (case
/// `n`, its `k`th fresh constant, left to right and depth first) for its fields. A field whose
/// type is another member of the instance's SCC is split once more, by its constructors, while
/// the total case count stays ≤ [`MAX_CASES`] (fields considered in constructor then field
/// order); otherwise it stays a free constant. Each fresh constant `h` of exactly input `i`'s
/// instance gets the ground hypothesis `(|prop| x_0 … h … x_n)` and, when there are other
/// inputs, `(forall ((|y_j| S_j)…) (=> (and (valid y_j)…) (|prop| y_0 … h … y_n)))`, the
/// hypothesis as general as possible. A case with such a `forall` is asked first without it
/// (V5.1, Task 10): z3 can loop instantiating it where the ground hypotheses alone suffice
/// (`(len (insert x xs))` times out with it and is proved in about a second without).
pub fn induction(p: &Program, e: &Encoded, i: usize) -> Vec<Case> {
    let Some(MTy::Data(d)) = p.params.get(i).cloned() else {
        return Vec::new();
    };
    let Some(scc) = e.recursive_scc(d) else {
        return Vec::new();
    };
    let ctors = &p.datas[d].ctors;
    // Which fields are split, greedily, while the total stays within the cap; per constructor,
    // the number of choices of each split field.
    let mut counts = vec![1usize; ctors.len()];
    let mut split: Vec<Vec<bool>> = Vec::with_capacity(ctors.len());
    let mut radix: Vec<Vec<usize>> = Vec::with_capacity(ctors.len());
    for (k, c) in ctors.iter().enumerate() {
        let (mut s, mut r) = (Vec::new(), Vec::new());
        for t in &c.fields {
            let mut split_here = false;
            if let MTy::Data(f) = t
                && *f != d
                && scc.contains(f)
            {
                let m = p.datas[*f].ctors.len();
                let total: usize = counts.iter().sum();
                if total - counts[k] + counts[k] * m <= MAX_CASES {
                    counts[k] *= m;
                    split_here = true;
                    r.push(m);
                }
            }
            s.push(split_here);
        }
        split.push(s);
        radix.push(r);
    }
    let cx = Cx {
        p,
        e,
        xs: inputs(e),
        i,
        d,
    };
    let mut cases = Vec::new();
    for k in 0..ctors.len() {
        let mut choice = vec![0usize; radix[k].len()];
        loop {
            cases.push(cx.case(k, &split[k], &choice, cases.len()));
            if !advance(&mut choice, &radix[k]) {
                break;
            }
        }
    }
    cases
}

/// Steps the odometer `choice` (digit `j` below `radix[j]`, the last digit least significant)
/// to its next value; false when it wraps back to all zeros.
fn advance(choice: &mut [usize], radix: &[usize]) -> bool {
    for j in (0..choice.len()).rev() {
        choice[j] += 1;
        if choice[j] < radix[j] {
            return true;
        }
        choice[j] = 0;
    }
    false
}

/// What every case of one induction shares: induction on input `i`, of instance `d`.
struct Cx<'a> {
    p: &'a Program,
    e: &'a Encoded,
    /// The inputs' names.
    xs: Vec<String>,
    i: usize,
    d: DataId,
}

/// `head` applied to `args`, or `head` alone when there are none.
fn apply(head: &str, args: &[String]) -> String {
    if args.is_empty() {
        head.to_string()
    } else {
        format!("({head} {})", args.join(" "))
    }
}

/// `(name args…)`, a case label's node: always parenthesised, as a pattern is.
fn pattern(name: &str, args: &[String]) -> String {
    if args.is_empty() {
        format!("({name})")
    } else {
        format!("({name} {})", args.join(" "))
    }
}

impl Cx<'_> {
    /// Case `n`: constructor `k`, with the fields marked in `split` taking the constructors in
    /// `choice` (in field order).
    fn case(&self, k: usize, split: &[bool], choice: &[usize], n: usize) -> Case {
        let Cx { p, e, xs, i, d } = self;
        let (i, d) = (*i, *d);
        let mut fresh: Vec<(String, MTy)> = Vec::new();
        let mut new = |t: &MTy| {
            let x = symbol(&format!("c{n}f{}", fresh.len()));
            fresh.push((x.clone(), t.clone()));
            x
        };
        let c = &p.datas[d].ctors[k];
        let mut choices = choice.iter();
        let (mut fields, mut shape) = (Vec::new(), Vec::new());
        for (t, s) in c.fields.iter().zip(split) {
            match (t, s) {
                (MTy::Data(f), true) => {
                    let j = *choices.next().expect("a choice per split field");
                    let sub = &p.datas[*f].ctors[j];
                    let args: Vec<String> = sub.fields.iter().map(&mut new).collect();
                    fields.push(apply(e.ctor(*f, j), &args));
                    shape.push(pattern(&sub.name, &vec!["_".to_string(); args.len()]));
                }
                _ => {
                    fields.push(new(t));
                    shape.push("_".into());
                }
            }
        }
        let term = apply(e.ctor(d, k), &fields);

        let mut script = e.decls.clone();
        let declare = |script: &mut String, x: &str, sort: &str, valid: Option<&String>| {
            let _ = writeln!(script, "(declare-const {x} {sort})");
            if let Some(v) = valid {
                let _ = writeln!(script, "(assert ({v} {x}))");
            }
        };
        for (j, (x, (sort, valid))) in xs.iter().zip(&e.inputs).enumerate() {
            if j != i {
                declare(&mut script, x, sort, valid.as_ref());
            }
        }
        for (x, t) in &fresh {
            declare(&mut script, x, &e.sort(t), e.valid(t).as_ref());
        }
        // The property's call with `at` for input `i` and `others` for the rest.
        let call = |at: &str, others: &[String]| {
            let args: Vec<&str> = (0..xs.len())
                .map(|j| if j == i { at } else { others[j].as_str() })
                .collect();
            format!("({} {})", e.entry, args.join(" "))
        };
        let ys: Vec<String> = (0..xs.len()).map(|j| symbol(&format!("y{j}"))).collect();
        let bound: Vec<String> = (0..xs.len())
            .filter(|&j| j != i)
            .map(|j| format!("({} {})", ys[j], e.inputs[j].0))
            .collect();
        let guards: Vec<String> = (0..xs.len())
            .filter(|&j| j != i)
            .filter_map(|j| e.inputs[j].1.as_ref().map(|v| format!("({v} {})", ys[j])))
            .collect();
        let mut base = true;
        // `script` also gets the generalised hypotheses, `ground` only the ground ones.
        let mut ground = script.clone();
        let mut generalised = false;
        for (h, _) in fresh.iter().filter(|(_, t)| *t == MTy::Data(d)) {
            base = false;
            for s in [&mut script, &mut ground] {
                let _ = writeln!(s, "(assert {})", call(h, xs));
            }
            if !bound.is_empty() {
                let body = call(h, &ys);
                let body = match guards.len() {
                    0 => body,
                    1 => format!("(=> {} {body})", guards[0]),
                    _ => format!("(=> (and {}) {body})", guards.join(" ")),
                };
                let _ = writeln!(script, "(assert (forall ({}) {body}))", bound.join(" "));
                generalised = true;
            }
        }
        let negated = format!("(assert (not {}))\n", call(&term, xs));
        let mut scripts = Vec::new();
        if generalised {
            scripts.push(ground + &negated);
        }
        scripts.push(script + &negated);
        Case {
            ctor: c.name.clone(),
            label: pattern(&c.name, &shape),
            base,
            queries: scripts
                .into_iter()
                .map(|script| Query {
                    script,
                    values: Vec::new(),
                })
                .collect(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode, mono};
    use alang_store::Codebase;

    /// Law `law` in `src`, monomorphised and encoded.
    fn program_of(src: &'static str, law: &'static str) -> (Program, Encoded) {
        crate::on_stack(move || {
            let mut c = Codebase::open_in_memory().unwrap();
            c.define(src).unwrap();
            let p = c
                .props()
                .unwrap()
                .into_iter()
                .find(|p| p.name == law)
                .unwrap();
            let prog = mono::property(&c, p.member, &p.name, None).unwrap();
            let enc = encode::encode(&prog, Default::default());
            (prog, enc)
        })
    }

    /// The plain query of law `law` in `src`.
    fn plain_of(src: &'static str, law: &'static str) -> Query {
        plain(&program_of(src, law).1)
    }

    #[test]
    fn inputs_are_declared_valid_and_the_property_negated() {
        let q = plain_of("(law l (fn (n c) (eq (char->int c) n)))", "l");
        assert_eq!(q.values, ["|x0|", "|x1|"]);
        let tail: Vec<&str> = q.script.lines().rev().take(4).collect();
        assert_eq!(
            tail,
            [
                "(assert (not (|prop| |x0| |x1|)))",
                "(assert (|valid:Char| |x1|))",
                "(declare-const |x1| (_ BitVec 21))",
                "(declare-const |x0| (_ BitVec 63))",
            ]
        );
    }

    #[test]
    fn a_property_without_inputs_is_negated_as_a_constant() {
        let q = plain_of("(law l (eq 1 1))", "l");
        assert!(q.values.is_empty());
        assert!(
            q.script.ends_with("(assert (not |prop|))\n"),
            "{}",
            q.script
        );
    }

    /// Law `law` in `src`, monomorphised, and its obligations.
    fn obligations_of(src: &'static str, law: &'static str) -> (Program, Vec<Obligation>) {
        let (prog, enc) = program_of(src, law);
        let os = crate::on_stack(|| definedness(&prog, &enc));
        (prog, os)
    }

    /// The obligation's last line, its assertion.
    fn assertion(o: &Obligation) -> &str {
        o.query.script.lines().last().unwrap()
    }

    #[test]
    fn a_let_bound_divisor_is_named_by_the_encoders_binder() {
        let (_, os) = obligations_of("(law l (fn (a b) (let ((d (- b 1))) (eq (/ a d) 0))))", "l");
        assert_eq!(os.len(), 1);
        assert_eq!(
            assertion(&os[0]),
            "(assert (let ((|l0| (bvsub |x1| (_ bv1 63)))) (= |l0| (_ bv0 63))))"
        );
        assert!(os[0].query.values.is_empty());
        assert!(
            os[0].query.script.contains(
                "(declare-const |x0| (_ BitVec 63))\n(declare-const |x1| (_ BitVec 63))\n"
            )
        );
    }

    #[test]
    fn nested_sites_and_guards_build_the_documented_formula() {
        let (_, os) = obligations_of(
            "(law l (fn (a b) (if (eq b 0) true (eq (/ (/ a b) b) 0))))",
            "l",
        );
        // In walk order the inner division is site 0, the outer site 1.
        assert_eq!(os.len(), 2);
        assert_eq!(
            assertion(&os[0]),
            "(assert (ite (= |x1| (_ bv0 63)) false (= |x1| (_ bv0 63))))"
        );
        assert_eq!(
            assertion(&os[1]),
            "(assert (ite (= |x1| (_ bv0 63)) false (= |x1| (_ bv0 63))))"
        );
        let (_, os) = obligations_of(
            "(law l (fn (a b) (match (/ a b) (0 (eq (% a b) 0)) (_ true))))",
            "l",
        );
        // The scrutinee's division is a disjunct before the chain; the arm's only in its arm.
        assert_eq!(assertion(&os[0]), "(assert (= |x1| (_ bv0 63)))");
        assert_eq!(
            assertion(&os[1]),
            "(assert (let ((|l0| (bvsdiv |x0| |x1|))) (ite (= |l0| (_ bv0 63)) (= |x1| (_ bv0 63)) false)))"
        );
    }

    #[test]
    fn a_polymorphic_callee_has_a_site_per_instance_over_its_own_parameters() {
        let (p, os) = obligations_of(
            "(def pdiv (fn (x d) (/ 10 d)))
(law l (fn (d) (eq (pdiv 1 d) (pdiv true d))))",
            "l",
        );
        assert_eq!(p.sites.len(), 2);
        assert_eq!(os.len(), 2);
        let funs: Vec<_> = p.sites.iter().map(|s| s.fun).collect();
        assert!(
            funs[0].is_some() && funs[1].is_some() && funs[0] != funs[1],
            "{funs:?}"
        );
        assert_eq!(p.sites[0].path, p.sites[1].path);
        for o in &os {
            // Over the callee's parameters, not the law's inputs.
            assert!(
                o.query
                    .script
                    .contains("(declare-const |p1| (_ BitVec 63))")
            );
            assert!(!o.query.script.contains("(declare-const |x0|"));
            assert_eq!(assertion(o), "(assert (= |p1| (_ bv0 63)))");
        }
    }

    #[test]
    fn a_caf_site_has_no_parameters() {
        let (p, os) = obligations_of("(def k (/ 10 3))\n(law l (eq k 3))", "l");
        assert_eq!(os.len(), 1);
        assert!(p.sites[0].fun.is_some());
        assert!(!os[0].query.script.contains("(declare-const"));
        assert_eq!(assertion(&os[0]), "(assert (= (_ bv3 63) (_ bv0 63)))");
    }

    #[test]
    fn obligations_leave_recursive_functions_uninterpreted() {
        let src = "(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))
(def two (fn (n) (+ n 2)))
(data (List a) (Nil) (Cons a (List a)))
(law l (fn (xs) (eq (/ 10 (two (length xs))) 1)))";
        let (_, enc) = program_of(src, "l");
        let (_, os) = obligations_of(src, "l");
        // The plain query keeps the definitions.
        assert!(
            enc.decls.contains("(define-fun-rec |f:length<Int>| "),
            "{}",
            enc.decls
        );
        for o in &os {
            let script = &o.query.script;
            assert!(!script.contains("define-fun-rec") && !script.contains("define-funs-rec"));
            assert!(
                script.contains("(declare-fun |f:length<Int>| (|T:List<Int>|) (_ BitVec 63))"),
                "{script}"
            );
            // Non-recursive functions and the entry keep their definitions.
            assert!(script.contains("(define-fun |f:two| "), "{script}");
            assert!(script.contains("(define-fun |prop| "), "{script}");
        }
        // Everything else is the same text.
        let strip = |s: &str| {
            s.lines()
                .filter(|l| !l.contains("|f:length<Int>| (("))
                .filter(|l| !l.starts_with("(declare-fun |f:length"))
                .collect::<Vec<_>>()
                .join("\n")
        };
        assert_eq!(strip(&enc.decls), strip(&enc.opaque_decls));
    }

    const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
(def length (fn (xs) (match xs ((Nil) 0) ((Cons _ r) (+ 1 (length r))))))\n";

    /// Law `law` in `LIST` + `src`, encoded, and its induction cases on input `i`.
    fn cases_of(src: &str, law: &'static str, i: usize) -> (Encoded, Vec<Case>) {
        let src: &'static str = Box::leak(format!("{LIST}{src}").into_boxed_str());
        let (prog, enc) = program_of(src, law);
        let cases = crate::on_stack(|| induction(&prog, &enc, i));
        (enc, cases)
    }

    /// The case's last (most general) script's lines after `e`'s declarations.
    fn tail<'c>(e: &Encoded, c: &'c Case) -> Vec<&'c str> {
        tail_of(e, c.queries.last().unwrap())
    }

    /// The query's script's lines after `e`'s declarations.
    fn tail_of<'q>(e: &Encoded, q: &'q Query) -> Vec<&'q str> {
        assert!(q.script.starts_with(&e.decls));
        q.script[e.decls.len()..].lines().collect()
    }

    fn labels(cs: &[Case]) -> Vec<&str> {
        cs.iter().map(|c| c.label.as_str()).collect()
    }

    #[test]
    fn candidates_are_inputs_of_recursive_data_in_parameter_order() {
        let src = format!(
            "{LIST}(data P (P Int))\n(data T (L) (N T T))\n(law l (fn (n p t xs) (eq (+ (length xs) (match p ((P k) k))) (match t ((L) n) ((N _ _) n)))))"
        );
        let (prog, enc) = program_of(Box::leak(src.into_boxed_str()), "l");
        assert_eq!(candidates(&prog, &enc), [2, 3]);
        let (prog, enc) = program_of("(law l (fn (n) (eq n n)))", "l");
        assert!(candidates(&prog, &enc).is_empty());
        assert!(induction(&prog, &enc, 0).is_empty());
    }

    #[test]
    fn a_case_has_fresh_fields_hypotheses_and_the_negated_term() {
        let (enc, cs) = cases_of(
            "(law len-append (fn (a b) (eq (length (append a b)) (+ (length a) (length b)))))",
            "len-append",
            0,
        );
        assert_eq!(cs.len(), 2);
        assert_eq!(labels(&cs), ["(Nil)", "(Cons _ _)"]);
        assert_eq!((cs[0].ctor.as_str(), cs[0].base), ("Nil", true));
        assert_eq!((cs[1].ctor.as_str(), cs[1].base), ("Cons", false));
        for q in cs.iter().flat_map(|c| &c.queries) {
            assert!(q.values.is_empty(), "a sat is never decoded");
        }
        // The base case has no hypotheses to generalise; the step is asked with the ground
        // hypothesis alone first.
        assert_eq!((cs[0].queries.len(), cs[1].queries.len()), (1, 2));
        assert_eq!(
            tail_of(&enc, &cs[1].queries[0]),
            [
                "(declare-const |x1| |T:List<Int>|)",
                "(declare-const |c1f0| (_ BitVec 63))",
                "(declare-const |c1f1| |T:List<Int>|)",
                "(assert (|prop| |c1f1| |x1|))",
                "(assert (not (|prop| (|T:List<Int>.Cons| |c1f0| |c1f1|) |x1|)))",
            ]
        );
        assert_eq!(
            tail(&enc, &cs[0]),
            [
                "(declare-const |x1| |T:List<Int>|)",
                "(assert (not (|prop| |T:List<Int>.Nil| |x1|)))",
            ]
        );
        assert_eq!(
            tail(&enc, &cs[1]),
            [
                "(declare-const |x1| |T:List<Int>|)",
                "(declare-const |c1f0| (_ BitVec 63))",
                "(declare-const |c1f1| |T:List<Int>|)",
                "(assert (|prop| |c1f1| |x1|))",
                "(assert (forall ((|y1| |T:List<Int>|)) (|prop| |c1f1| |y1|)))",
                "(assert (not (|prop| (|T:List<Int>.Cons| |c1f0| |c1f1|) |x1|)))",
            ]
        );
    }

    #[test]
    fn hypotheses_are_guarded_by_validity_and_fresh_chars_asserted_valid() {
        let (enc, cs) = cases_of(
            "(law l (fn (c xs) (if (eq c #\\a) true (eq (length (Cons c xs)) (+ 1 (length xs))))))",
            "l",
            1,
        );
        assert_eq!(
            tail(&enc, &cs[1]),
            [
                "(declare-const |x0| (_ BitVec 21))",
                "(assert (|valid:Char| |x0|))",
                "(declare-const |c1f0| (_ BitVec 21))",
                "(assert (|valid:Char| |c1f0|))",
                "(declare-const |c1f1| |T:List<Char>|)",
                "(assert (|valid:T:List<Char>| |c1f1|))",
                "(assert (|prop| |x0| |c1f1|))",
                "(assert (forall ((|y0| (_ BitVec 21))) (=> (|valid:Char| |y0|) (|prop| |y0| |c1f1|))))",
                "(assert (not (|prop| |x0| (|T:List<Char>.Cons| |c1f0| |c1f1|))))",
            ]
        );
    }

    #[test]
    fn a_field_of_another_scc_member_is_split_once() {
        let (_, cs) = cases_of(
            "(data Tree (Node Int Forest))
(data Forest (FNil) (FCons Tree Forest))
(def fsize (fn (f) (match f ((FNil) 0) ((FCons _ r) (+ 1 (fsize r))))))
(law l (fn (f) (>= (fsize f) 0)))",
            "l",
            0,
        );
        assert_eq!(labels(&cs), ["(FNil)", "(FCons (Node _ _) _)"]);
        assert_eq!(
            cs[1].queries.len(),
            1,
            "no other inputs, nothing to generalise"
        );
        let s = &cs[1].queries[0].script;
        // The Tree field is split into its one constructor; both Forests get hypotheses.
        assert!(
            s.ends_with(
                "(assert (|prop| |c1f1|))\n(assert (|prop| |c1f2|))\n\
                 (assert (not (|prop| (|T:Forest.FCons| (|T:Tree.Node| |c1f0| |c1f1|) |c1f2|))))\n"
            ),
            "{s}"
        );
    }

    #[test]
    fn splitting_stops_at_the_case_cap() {
        // A: A0 | A1 B B, B with five constructors: the first B field splits (6 cases), the
        // second would make 26 > 16 and stays a free constant.
        let (_, cs) = cases_of(
            "(data A (A0) (A1 B B))
(data B (B0 A) (B1 A) (B2 A) (B3 A) (B4 A))
(def a-ok (fn (a) (match a ((A0) true) ((A1 _ _) true))))
(law l (fn (a) (a-ok a)))",
            "l",
            0,
        );
        assert_eq!(
            labels(&cs),
            [
                "(A0)",
                "(A1 (B0 _) _)",
                "(A1 (B1 _) _)",
                "(A1 (B2 _) _)",
                "(A1 (B3 _) _)",
                "(A1 (B4 _) _)"
            ]
        );
        assert!(cs[0].base);
        assert!(cs[1..].iter().all(|c| !c.base && c.ctor == "A1"));
        for (n, c) in cs.iter().enumerate().skip(1) {
            let j = n - 1;
            assert!(
                c.queries[0].script.ends_with(&format!(
                    "(assert (|prop| |c{n}f0|))\n(assert (not (|prop| (|T:A.A1| (|T:B.B{j}| |c{n}f0|) |c{n}f1|))))\n"
                )),
                "{}",
                c.queries[0].script
            );
        }
    }

    #[test]
    fn the_odometer_counts_with_the_last_digit_fastest() {
        let radix = [2, 3];
        let mut choice = vec![0, 0];
        let mut seen = vec![choice.clone()];
        while advance(&mut choice, &radix) {
            seen.push(choice.clone());
        }
        assert_eq!(
            seen,
            [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]].map(|c| c.to_vec())
        );
        assert_eq!(choice, [0, 0]);
        assert!(!advance(&mut [], &[]));
    }

    /// The solver's answer to each of the first `n` cases of induction on input 0 of `law`
    /// in `src`; empty without a solver.
    fn answers(src: &str, law: &'static str, n: usize) -> Vec<(String, crate::Answer)> {
        let Some(spec) = crate::test_solver() else {
            return Vec::new();
        };
        let (_, cs) = cases_of(src, law, 0);
        let mut s = crate::Solver::start(&spec).unwrap();
        cs.iter()
            .take(n)
            .map(|c| {
                let r = s.query(
                    c.queries.last().unwrap(),
                    std::time::Duration::from_secs(20),
                );
                assert_eq!(r.values, None, "no model is asked for");
                (c.label.clone(), r.answer)
            })
            .collect()
    }

    #[test]
    fn a_false_step_is_sat() {
        let got = answers("(law short (fn (xs) (< (length xs) 3)))", "short", 2);
        if got.is_empty() {
            return;
        }
        assert_eq!(
            got,
            [
                ("(Nil)".into(), crate::Answer::Unsat),
                ("(Cons _ _)".into(), crate::Answer::Sat)
            ]
        );
    }

    #[test]
    fn a_law_wrong_only_at_its_base_is_sat_there() {
        let got = answers(
            "(law nonempty (fn (xs) (match xs ((Nil) false) ((Cons _ r) (>= (length r) 0)))))",
            "nonempty",
            1,
        );
        if got.is_empty() {
            return;
        }
        // Only the base case: the step needs induction itself.
        assert_eq!(got, [("(Nil)".into(), crate::Answer::Sat)]);
    }
}
