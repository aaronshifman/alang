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
            // tests/http_stress.rs runs it). `letrec` has no source map until LR1 Task 7, which
            // removes this exception.
            if p.extension().is_some_and(|x| x == "alang")
                && p.file_stem()
                    .is_some_and(|s| s != "http_stress" && s != "letrec")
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
                // Every marked application, `if`, `match` and `handle` is a stop (which `let`s stop is the
                // map's choice)...
                for f in &funs {
                    for mk in f.blocks.iter().flat_map(|b| &b.marks) {
                        if !mk.body
                            && matches!(
                                pre[mk.node as usize],
                                HCore::App(..)
                                    | HCore::If(..)
                                    | HCore::Match { .. }
                                    | HCore::Handle { .. }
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
