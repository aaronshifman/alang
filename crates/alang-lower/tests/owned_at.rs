//! `owned_at` against an independent forward walk of the reference-counted IR: the walk starts
//! from the parameters, applies each statement, and follows jumps and switches. Every pc of
//! every function lowered from the interpreter corpus must agree, merges must agree, and a
//! return or tail call must own exactly its operands.
#![allow(clippy::result_large_err)]

use std::collections::BTreeMap;

use alang_lower::*;
use alang_store::Codebase;
use alang_syntax::parse_expr;
use alang_types::check_expr;

type M = BTreeMap<Var, i64>;

fn add(m: &mut M, v: Var, d: i64, ctx: &str) {
    let c = m.entry(v).or_default();
    *c += d;
    assert!(*c >= 0, "negative count for {v} at {ctx}");
    if *c == 0 {
        m.remove(&v);
    }
}

fn flat(m: &M) -> Vec<Var> {
    m.iter()
        .flat_map(|(v, c)| std::iter::repeat_n(*v, *c as usize))
        .collect()
}

fn consumed(op: &Op) -> Vec<Var> {
    match op {
        Op::Alloc { fields: xs, .. }
        | Op::Call { args: xs, .. }
        | Op::MakeClosure { captured: xs, .. }
        | Op::Perform { args: xs, .. } => xs.clone(),
        Op::CallClosure { clo, arg } => vec![*clo, *arg],
        Op::Handle {
            body, clauses, ret, ..
        } => std::iter::once(*body)
            .chain(clauses.iter().copied())
            .chain(*ret)
            .collect(),
        _ => vec![],
    }
}

/// Checks every pc of `f`; returns how many were checked.
fn check_fun(f: &Fun) -> usize {
    let n = f.blocks.len();
    let mut entry: Vec<Option<M>> = vec![None; n];
    let mut m0 = M::new();
    for p in &f.params {
        add(&mut m0, *p, 1, "params");
    }
    entry[0] = Some(m0);
    let mut work = vec![0usize];
    let mut done = vec![false; n];
    let live = liveness(f);
    let mut checks = 0;
    while let Some(bi) = work.pop() {
        if done[bi] {
            continue;
        }
        done[bi] = true;
        let b = &f.blocks[bi];
        let mut m = entry[bi].clone().unwrap();
        for pc in 0..=b.stmts.len() {
            // Expected owned_at(pc): m after stmts[..pc-1], then stmt pc-1's consumes.
            let mut exp = m.clone();
            if pc > 0 {
                // `m` is the state after `stmts[..pc - 1]`.
                if let Stmt::Let(_, op) = &b.stmts[pc - 1] {
                    for c in consumed(op) {
                        add(&mut exp, c, -1, "exp");
                    }
                } else {
                    // Inc and Dec run fully.
                    match &b.stmts[pc - 1] {
                        Stmt::Inc(v) => add(&mut exp, *v, 1, "exp"),
                        Stmt::Dec(v) => add(&mut exp, *v, -1, "exp"),
                        _ => {}
                    }
                }
            }
            let got = owned_at(f, &live, bi as u32, pc);
            assert_eq!(
                got,
                flat(&exp),
                "fun {} block {bi} pc {pc}\n{:#?}",
                f.name,
                f
            );
            checks += 1;
            if pc > 0 {
                let ctx = format!("{} b{bi} s{}", f.name, pc - 1);
                match &b.stmts[pc - 1] {
                    Stmt::Inc(v) => add(&mut m, *v, 1, &ctx),
                    Stmt::Dec(v) => add(&mut m, *v, -1, &ctx),
                    Stmt::Let(d, op) => {
                        for c in consumed(op) {
                            add(&mut m, c, -1, &ctx);
                        }
                        add(&mut m, *d, 1, &ctx);
                    }
                }
            }
        }
        // m: state after all stmts.
        let ctx = format!("{} b{bi} term", f.name);
        let push =
            |t: usize, s: M, entry: &mut Vec<Option<M>>, work: &mut Vec<usize>| match &entry[t] {
                Some(e) => assert_eq!(e, &s, "merge mismatch at {} block {t}", f.name),
                None => {
                    entry[t] = Some(s);
                    work.push(t);
                }
            };
        match &b.term {
            Term::Ret(x) => {
                let mut r = M::new();
                add(&mut r, *x, 1, &ctx);
                assert_eq!(m, r, "{ctx}");
            }
            Term::TailCall { args, .. } => {
                let mut r = M::new();
                for a in args {
                    add(&mut r, *a, 1, &ctx);
                }
                assert_eq!(m, r, "{ctx}");
            }
            Term::TailCallClosure { clo, arg } => {
                let mut r = M::new();
                add(&mut r, *clo, 1, &ctx);
                add(&mut r, *arg, 1, &ctx);
                assert_eq!(m, r, "{ctx}");
            }
            Term::Jump { target, args } => {
                let mut s = m.clone();
                for a in args {
                    add(&mut s, *a, -1, &ctx);
                }
                for p in &f.blocks[*target as usize].params {
                    add(&mut s, *p, 1, &ctx);
                }
                push(*target as usize, s, &mut entry, &mut work);
            }
            Term::SwitchTag { .. } | Term::SwitchInt { .. } => {
                for t in b.term.successors() {
                    push(t as usize, m.clone(), &mut entry, &mut work);
                }
            }
            Term::Unreachable => {}
        }
    }
    checks
}

#[test]
fn owned_at_matches_forward_ownership_on_the_corpus() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../alang-interp/tests/corpus");
    let mut total = 0;
    let mut funs = 0;
    for e in std::fs::read_dir(dir).unwrap() {
        let path = e.unwrap().path();
        if path.extension().is_none_or(|e| e != "alang") {
            continue;
        }
        let src = std::fs::read_to_string(&path).unwrap();
        let mut c = Codebase::open_in_memory().unwrap();
        c.define(&src).unwrap();
        let cx = c.eval_context().unwrap();
        let d = check_expr(cx.env(), &parse_expr("(main)").unwrap()).unwrap();
        let h = cx.convert(&d).unwrap();
        // Programs lowering refuses (splices, for one) have nothing to check.
        let Ok(p) = lower(&c, &h) else { continue };
        for f in &p.funs {
            total += check_fun(f);
            funs += 1;
        }
    }
    assert!(funs > 0 && total > 0, "the corpus checked nothing");
}

#[test]
fn owned_at_matches_forward_ownership_with_handlers() {
    let defs = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))\n\
                (def g get)\n\
                (def p put)\n\
                (def run (fn (s) (handle (put (+ (get) 1)) (put (v k) (k unit)) (get (k) (k s)))))\n\
                (def f (fn (x) (let ((y (get))) (+ x y))))\n\
                (effect Two (two : (-> Int Int Int)))\n\
                (def q (fn (c s) (if c (put s) (put s))))\n\
                (def m (fn (o) (match o ((None) 0) ((Some z) (handle (two z z) (two (a b k) (k (+ a b))))))))";
    let expr = "(handle (let ((r (run 1)) (u (p 3)) (w (q true 4))) (+ (+ (f 1) (g)) (m (Some 2)))) \
                (get (k) (k 2)) (put (v k) (k unit)) (return (x) (+ x 1)))";
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(defs).unwrap();
    let cx = c.eval_context().unwrap();
    let d = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    let h = cx.convert(&d).unwrap();
    let p = lower(&c, &h).unwrap();
    p.validate().unwrap();
    let mut seen = 0;
    for f in &p.funs {
        check_fun(f);
        seen += f
            .blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .filter(|s| matches!(s, Stmt::Let(_, Op::Handle { .. } | Op::Perform { .. })))
            .count();
    }
    assert!(seen >= 9, "{seen} handles and performs");
}
