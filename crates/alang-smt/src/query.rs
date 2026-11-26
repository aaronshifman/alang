//! Query construction: the plain query (the negated property over free inputs) and the
//! definedness obligations of division sites (A1).

use std::collections::HashSet;
use std::fmt::Write as _;

use crate::encode::{Encoded, Printer, ZERO};
use crate::mono::{FunId, MExpr, MTy, Program, SiteId};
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
    let call = if xs.is_empty() {
        e.entry.clone()
    } else {
        format!("({} {})", e.entry, xs.join(" "))
    };
    let _ = writeln!(script, "(assert (not {call}))");
    Query { script, values: xs }
}

/// One per division site (A1): `unsat` means the site can't divide by zero.
#[derive(Debug, Clone)]
pub struct Obligation {
    /// The site, an index into [`Program::sites`].
    pub site: SiteId,
    /// [`Encoded::opaque_decls`], the body's parameters declared valid, and `(assert Z_s)`;
    /// no values.
    pub query: Query,
}

/// The definedness obligations of `p`'s division sites, in site order (A1, Task 5b).
///
/// Site `s` in body `B` (its function's body over that function's parameters `|p0|…`, or the
/// property's over its inputs `|x0|…`, declared free and valid) asks `Z_s(B)`: "evaluating `B`
/// reaches `s` with a zero divisor". `Z` is printed with the encoder's own [`Printer`], so its
/// lets and match binders are the encoding's:
/// - `Z_s(e) = false` when `s` is not inside `e`;
/// - `Div(_, s', a, b)`: `Z_s(a) ∨ Z_s(b) ∨ (s' = s ∧ ENC(b) = 0)`;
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
        .map(|s| {
            let fun = p.sites[s].fun;
            let (params, body) = match fun {
                Some(f) => (&p.funs[f].params, &p.funs[f].body),
                None => (&p.params, &p.body),
            };
            let mut script = e.opaque_decls.clone();
            declare(&mut script, e, fun, params);
            let mut inside = HashSet::new();
            assert!(
                contains(body, s, &mut inside),
                "site {s} ({}) is not in its body",
                p.sites[s].path
            );
            let mut pr = e.printer(fun);
            let mut z = String::new();
            zero(&mut pr, body, s, &inside, &mut z);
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

/// Declares `fun`'s parameters (of types `params`) and asserts each one's validity (A10).
fn declare(script: &mut String, e: &Encoded, fun: Option<FunId>, params: &[MTy]) {
    for (x, t) in e.param_names(fun).iter().zip(params) {
        let _ = writeln!(script, "(declare-const {x} {})", e.sort(t));
        if let Some(v) = e.valid(t) {
            let _ = writeln!(script, "(assert ({v} {x}))");
        }
    }
}

/// Records in `inside` every node of `e` that contains site `s`; returns whether `e` does.
fn contains(e: &MExpr, s: SiteId, inside: &mut HashSet<*const MExpr>) -> bool {
    let mut any = |xs: &mut dyn Iterator<Item = &MExpr>| {
        // Every child is visited (no short-circuit): a site can't occur twice, but this keeps
        // the record complete whatever mono emits.
        xs.fold(false, |acc, x| contains(x, s, inside) | acc)
    };
    let here = match e {
        MExpr::Int(_) | MExpr::Bool(_) | MExpr::Char(_) | MExpr::Unit | MExpr::Var(_) => false,
        MExpr::Call(_, args) | MExpr::Prim(_, args) | MExpr::Ctor(_, _, args) => {
            any(&mut args.iter())
        }
        MExpr::Div(_, s2, a, b) => any(&mut [&**a, &**b].into_iter()) | (*s2 == s),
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

/// `Z_s(e)` (see [`definedness`]) into `out`, with `pr` holding `e`'s binders.
fn zero(
    pr: &mut Printer<'_>,
    e: &MExpr,
    s: SiteId,
    inside: &HashSet<*const MExpr>,
    out: &mut String,
) {
    let has = |x: &MExpr| inside.contains(&(x as *const MExpr));
    if !has(e) {
        out.push_str("false");
        return;
    }
    // Z of each operand that holds `s`; the others contribute `false`.
    let z = |pr: &mut Printer<'_>, xs: &mut dyn Iterator<Item = &MExpr>| -> Vec<String> {
        xs.filter(|x| has(x))
            .map(|x| {
                let mut o = String::new();
                zero(pr, x, s, inside, &mut o);
                o
            })
            .collect()
    };
    let text = match e {
        MExpr::Int(_) | MExpr::Bool(_) | MExpr::Char(_) | MExpr::Unit | MExpr::Var(_) => {
            unreachable!("a leaf holds no site")
        }
        MExpr::Call(_, args) | MExpr::Prim(_, args) | MExpr::Ctor(_, _, args) => {
            or(z(pr, &mut args.iter()))
        }
        MExpr::Div(_, s2, a, b) => {
            let mut parts = z(pr, &mut [&**a, &**b].into_iter());
            if *s2 == s {
                parts.push(format!("(= {} {ZERO})", pr.expr(b)));
            }
            or(parts)
        }
        MExpr::Eq(_, a, b) | MExpr::Compare(_, a, b) => or(z(pr, &mut [&**a, &**b].into_iter())),
        MExpr::Let(_, v, body) => {
            let mut parts = z(pr, &mut std::iter::once(&**v));
            if has(body) {
                let mut o = String::new();
                pr.let_in(v, &mut o, &mut |pr, o| zero(pr, body, s, inside, o));
                parts.push(o);
            }
            or(parts)
        }
        MExpr::If(c, t, f) => {
            let mut parts = z(pr, &mut std::iter::once(&**c));
            if has(t) || has(f) {
                let c = pr.expr(c);
                let mut o = format!("(ite {c} ");
                zero(pr, t, s, inside, &mut o);
                o.push(' ');
                zero(pr, f, s, inside, &mut o);
                o.push(')');
                parts.push(o);
            }
            or(parts)
        }
        MExpr::Match(_, scrut, arms) => {
            let mut parts = z(pr, &mut std::iter::once(&**scrut));
            if arms.iter().any(|(_, rhs)| has(rhs)) {
                let mut o = String::new();
                pr.match_chain(scrut, arms, &mut o, &mut |pr, rhs, o| {
                    zero(pr, rhs, s, inside, o)
                });
                parts.push(o);
            }
            or(parts)
        }
    };
    out.push_str(&text);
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
}
