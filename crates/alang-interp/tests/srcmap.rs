//! The source map is total and correct over the corpus: every node of every reachable member
//! gets a path whose expression re-parses to itself.
use alang_interp::{Budget, CapturedIo, Config, Expansions, Phase, prepare};
use alang_lower::Program;
use alang_store::{Codebase, HCore};

fn corpus_files() -> Vec<std::path::PathBuf> {
    let mut v = Vec::new();
    for dir in ["tests/corpus", "tests/concurrent"] {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            if p.extension().is_some_and(|x| x == "alang") {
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
            // Lowering's marks agree with the map's stops: every marked application, `if` and
            // `match` is a stop (which `let`s stop is the map's choice).
            if !matches!(body, HCore::Splice(_)) {
                for f in prog.funs.iter().filter(|f| f.origin == Some((*h, *i))) {
                    for mk in f.blocks.iter().flat_map(|b| &b.marks) {
                        if !mk.body
                            && matches!(
                                pre[mk.node as usize],
                                HCore::App(..) | HCore::If(..) | HCore::Match { .. }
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
            }
            checked += 1;
        }
    }
    assert!(checked > 50, "{checked}");
}
