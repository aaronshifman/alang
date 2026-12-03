//! The source map is total and correct over the corpus: every node of every reachable member
//! gets a path whose expression re-parses to itself.
use alang_interp::{Budget, CapturedIo, Config, Expansions, Phase, prepare};
use alang_lower::Program;
use std::collections::HashSet;

use alang_store::{Binder, Codebase, HCore};

fn corpus_files() -> Vec<std::path::PathBuf> {
    let mut v = Vec::new();
    for dir in ["tests/corpus", "tests/concurrent"] {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            // `http_stress` uses std.http, and these codebases hold no std (alang-mcp's
            // tests/http_stress.rs runs it).
            if p.extension().is_some_and(|x| x == "alang")
                && p.file_stem().is_some_and(|s| s != "http_stress")
            {
                v.push(p);
            }
        }
    }
    v.sort();
    v
}

/// The program `eval` would run for `src`.
fn program(cb: &Codebase, src: &str) -> Program {
    let cx = cb.eval_context().unwrap();
    let (d, e) = alang_syntax::parse_eval(src).unwrap();
    let e = cx.resolve_expr(&d, &e).unwrap();
    let checked = alang_types::check_expr(cx.env(), &e).unwrap();
    let def = cx.convert(&checked).unwrap();
    let config = Config::default();
    let mut budget = Budget::new(&config);
    prepare(
        cb,
        &cx,
        &def,
        Phase::Eval,
        &config,
        &mut budget,
        &mut CapturedIo::default(),
        &mut Expansions::default(),
    )
    .unwrap_or_else(|d| panic!("{d:#?}"))
}

#[test]
fn every_reachable_member_of_the_corpus_has_a_total_map() {
    let mut checked = 0;
    let mut binders = 0;
    for path in corpus_files() {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define(&std::fs::read_to_string(&path).unwrap())
            .unwrap_or_else(|d| panic!("{}: {d:#?}", path.display()));
        let prog = program(&cb, "(main)");
        for (h, i) in prog.members.keys() {
            let m = cb
                .source_map(h, *i)
                .unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
            let group = cb.term_group(h).unwrap();
            let body = &group[*i as usize].body;
            let pre = body.preorder();
            assert_eq!(m.len(), pre.len(), "{}", path.display());
            for n in 0..m.len() as u32 {
                let e = m.expr(n);
                let text = e.to_sexpr().to_string();
                let again = alang_syntax::parse_expr(&text).unwrap();
                // Equal, or (for `-0.0`/NaN literals, which defeat `PartialEq`) equal as text.
                assert!(
                    again == *e || again.to_sexpr().to_string() == text,
                    "{}: node {n} at {}",
                    path.display(),
                    m.path(n)
                );
                assert!(
                    m.kind_agrees(n, pre[n as usize]),
                    "{}: node {n} at {}",
                    path.display(),
                    m.path(n)
                );
                assert!(!m.text(n).is_empty());
            }
            // Expanded splice definitions point every origin at their splice (A4), so only
            // ordinary members are compared with lowering.
            if !matches!(body, HCore::Splice(_)) {
                let funs: Vec<_> = prog
                    .funs
                    .iter()
                    .filter(|f| f.origin == Some((*h, *i)))
                    .collect();
                let marked: HashSet<u32> = funs
                    .iter()
                    .flat_map(|f| f.blocks.iter().flat_map(|b| &b.marks))
                    .map(|mk| mk.node)
                    .collect();
                // Every expression is marked (D2a), but stepping stops only at stops: every
                // marked application (but a spine's inner ones, in function position), `if`,
                // `match`, `handle` and `letrec` is a stop (which `let`s stop is the map's
                // choice)...
                let fun_pos: HashSet<*const HCore> = pre
                    .iter()
                    .filter_map(|e| match e {
                        HCore::App(f, _) => Some(&**f as *const HCore),
                        _ => None,
                    })
                    .collect();
                for f in &funs {
                    for mk in f.blocks.iter().flat_map(|b| &b.marks) {
                        let e = pre[mk.node as usize];
                        if !mk.body
                            && !fun_pos.contains(&(e as *const HCore))
                            && matches!(
                                e,
                                HCore::App(..)
                                    | HCore::If(..)
                                    | HCore::Match { .. }
                                    | HCore::Handle { .. }
                                    | HCore::LetRec { .. }
                            )
                        {
                            assert!(
                                m.is_stop(mk.node),
                                "{}: mark at node {} ({}) is not a stop",
                                path.display(),
                                mk.node,
                                m.path(mk.node)
                            );
                        }
                    }
                }
                // ...and every stop (quoted code has none) is marked somewhere.
                for n in (0..m.len() as u32).filter(|n| m.is_stop(*n)) {
                    assert!(
                        marked.contains(&n),
                        "{}: stop {n} ({}) has no mark",
                        path.display(),
                        m.path(n)
                    );
                }
                // Every binder lowering records is in scope somewhere in the map.
                let scoped: HashSet<Binder> = (0..m.len() as u32)
                    .flat_map(|n| m.scope(n))
                    .map(|(b, _)| b)
                    .collect();
                for f in &funs {
                    for (v, b) in &f.binders {
                        if *b != Binder::NONE {
                            assert!(
                                scoped.contains(b),
                                "{}: {v:?} holds {b:?}, which the map never has in scope",
                                path.display()
                            );
                            binders += 1;
                        }
                    }
                }
            }
            checked += 1;
        }
    }
    assert!(checked > 50, "{checked}");
    assert!(binders > 100, "{binders}");
}

#[test]
fn a_letrec_s_map_stops_at_the_letrec_its_member_bodies_and_its_body() {
    let mut cb = Codebase::open_in_memory().unwrap();
    cb.define(
        "(def ev? (fn (n) (letrec ((ev (fn (k) (if (eq k 0) true (od (- k 1))))) \
         (od (fn (k) (if (eq k 0) false (ev (- k 1)))))) (ev n))))",
    )
    .unwrap();
    let (h, i) = cb.eval_context().unwrap().resolver().term("ev?").unwrap();
    let m = cb.source_map(&h, i).unwrap();
    let stops: Vec<(String, String)> = (0..m.len() as u32)
        .filter(|n| m.is_stop(*n))
        .map(|n| (m.path(n).to_string(), m.text(n)))
        .collect();
    let stop = |p: &str, t: &str| (format!("ev?/body/fn-body{p}"), t.to_string());
    assert_eq!(
        stops,
        [
            stop("", "(letrec …)"),
            stop("/bind[0]/fn-body", "(if (eq k 0) true (od (- k 1)))"),
            stop("/bind[0]/fn-body/cond", "(eq k 0)"),
            stop("/bind[0]/fn-body/else", "(od (- k 1))"),
            stop("/bind[0]/fn-body/else/arg[0]", "(- k 1)"),
            stop("/bind[1]/fn-body", "(if (eq k 0) false (ev (- k 1)))"),
            stop("/bind[1]/fn-body/cond", "(eq k 0)"),
            stop("/bind[1]/fn-body/else", "(ev (- k 1))"),
            stop("/bind[1]/fn-body/else/arg[0]", "(- k 1)"),
            stop("/let-body", "(ev n)"),
        ]
    );
    // Both members are in scope in each value and in the body, as member sites of the letrec.
    let body = (0..m.len() as u32)
        .find(|n| m.path(*n).to_string() == "ev?/body/fn-body/let-body")
        .unwrap();
    let names: Vec<String> = m.scope(body).into_iter().map(|(_, s)| s).collect();
    assert_eq!(names, ["n", "ev", "od"]);
    let k = (0..m.len() as u32)
        .find(|n| m.path(*n).to_string() == "ev?/body/fn-body/bind[1]/fn-body")
        .unwrap();
    let scope = m.scope(k);
    let names: Vec<&str> = scope.iter().map(|(_, s)| s.as_str()).collect();
    assert_eq!(names, ["n", "ev", "od", "k"]);
    assert_eq!((scope[2].0.arm, scope[2].0.index), (0, 1));
    assert!(matches!(
        cb.term_group(&h).unwrap()[i as usize].body.preorder()[scope[2].0.node as usize],
        HCore::LetRec { .. }
    ));
}
