#![allow(clippy::result_large_err)]

use alang_lower::*;
use alang_store::{Codebase, HDef};
use alang_syntax::parse_expr;
use alang_types::check_expr;

/// A codebase holding `defs`, and `expr` checked and converted against it.
pub fn setup(defs: &str, expr: &str) -> (Codebase, HDef) {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap();
    }
    let cx = c.eval_context().unwrap();
    let d = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    let h = cx.convert(&d).unwrap();
    (c, h)
}

const LIST: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
                    (def len (fn (xs) (match xs ((Nil) 0) ((Cons _ t) (+ 1 (len t))))))\n\
                    (def two (+ 1 1))\n\
                    (def unused 5)";

#[test]
fn collects_what_the_entry_reaches() {
    let (c, h) = setup(LIST, "(+ two (len (Cons 1 (Nil))))");
    let col = collect(&c, &h).unwrap();
    let names: Vec<&str> = col.terms.values().map(|m| m.name.as_str()).collect();
    assert!(
        names.contains(&"len") && names.contains(&"two"),
        "{names:?}"
    );
    assert!(!names.contains(&"unused"));
    // The user's List, plus the prelude's three groups, which are always loaded.
    assert_eq!(col.data.len(), 4);
    assert!(col.data.contains_key(&alang_store::prelude_hash()));
    assert!(col.data.contains_key(&alang_store::net_prelude_hash()));
    assert!(col.data.contains_key(&alang_store::tls_prelude_hash()));
    let ctors = Ctors::new(&col.data);
    let names: Vec<(&str, u32)> = ctors
        .infos
        .iter()
        .take(2)
        .map(|i| (i.name.as_str(), i.arity))
        .collect();
    assert_eq!(names, [("Nil", 0), ("Cons", 2)]);
}

fn lowered(defs: &str, expr: &str) -> Program {
    let (c, h) = setup(defs, expr);
    let p = lower(&c, &h).unwrap();
    p.validate().unwrap_or_else(|e| panic!("{e}\n{p:#?}"));
    p
}

fn fun<'p>(p: &'p Program, name: &str) -> (FunId, &'p Fun) {
    let i = p
        .funs
        .iter()
        .position(|f| f.name == name)
        .unwrap_or_else(|| {
            panic!(
                "no function `{name}` in {:?}",
                p.funs.iter().map(|f| &f.name).collect::<Vec<_>>()
            )
        });
    (i as FunId, &p.funs[i])
}

fn ops(f: &Fun) -> Vec<&Op> {
    f.blocks
        .iter()
        .flat_map(|b| b.stmts.iter())
        .filter_map(|s| match s {
            Stmt::Let(_, op) => Some(op),
            _ => None,
        })
        .collect()
}

const ADD: &str = "(def add (fn (a b) (+ a b)))\n(def id (fn (x) x))";

#[test]
fn saturated_calls_to_known_functions_are_direct() {
    let p = lowered(ADD, "(add 1 2)");
    let (add, f) = fun(&p, "add");
    assert_eq!(f.params.len(), 2);
    assert!(ops(f).iter().any(|o| matches!(
        o,
        Op::Prim {
            prim: Prim::Add,
            ..
        }
    )));
    let entry = &p.funs[p.entry as usize];
    assert!(
        matches!(&entry.blocks[0].term, Term::TailCall { fun, args } if *fun == add && args.len() == 2)
    );
}

#[test]
fn partial_application_uses_curry_wrappers() {
    let p = lowered(ADD, "(add 1)");
    let (w, f) = fun(&p, "add/curry1");
    assert_eq!(f.params.len(), 2);
    let entry = &p.funs[p.entry as usize];
    assert!(ops(entry).iter().any(
        |o| matches!(o, Op::MakeClosure { fun, captured } if *fun == w && captured.len() == 1)
    ));
    // Builtins used as values get the same wrappers.
    let p = lowered("", "+");
    fun(&p, "+/curry0");
    fun(&p, "+/curry1");
}

#[test]
fn over_application_calls_the_result() {
    let p = lowered(ADD, "(id add 1 2)");
    let entry = &p.funs[p.entry as usize];
    let os = ops(entry);
    assert!(os.iter().any(|o| matches!(o, Op::Call { .. })));
    assert!(os.iter().any(|o| matches!(o, Op::CallClosure { .. })));
    assert!(matches!(
        entry.blocks.last().unwrap().term,
        Term::TailCallClosure { .. }
    ));
}

#[test]
fn cafs_are_globals() {
    let p = lowered("(def two (+ 1 1))", "two");
    assert_eq!(p.globals.len(), 1);
    assert_eq!(p.globals[0].name, "two");
    assert!(p.funs[p.globals[0].init as usize].params.is_empty());
    assert!(
        ops(&p.funs[p.entry as usize])
            .iter()
            .any(|o| matches!(o, Op::Global(0)))
    );
}

#[test]
fn closures_capture_their_free_variables() {
    let p = lowered("", "(fn (a b) (fn (c) (+ a b)))");
    let mut caps: Vec<usize> = p
        .funs
        .iter()
        .flat_map(ops)
        .filter_map(|o| match o {
            Op::MakeClosure { captured, .. } => Some(captured.len()),
            _ => None,
        })
        .collect();
    caps.sort();
    assert_eq!(caps, [0, 1, 2]);
}

#[test]
fn ifs_in_value_position_join() {
    let p = lowered("", "(+ 1 (if true 2 3))");
    let entry = &p.funs[p.entry as usize];
    assert!(entry.blocks.iter().any(|b| b.params.len() == 1));
}

#[test]
fn quote_lowers() {
    let p = lowered("", "(quote 1)");
    assert_eq!(code_ops(&p), [CodeOp::Lit]);
}

const PATS: &str = "(data (List a) (Nil) (Cons a (List a)))\n\
    (def describe (fn (xs) (match xs ((Nil) \"empty\") ((Cons 0 (Nil)) \"zero\") \
       ((Cons x (Cons y _)) (show (+ x y))) ((Cons _ (Nil)) \"one\"))))\n\
    (def greet (fn (s) (match s (\"hi\" 1) (\"bye\" 2) (_ 0))))\n\
    (def digit (fn (n) (match n (0 \"zero\") (1 \"one\") (_ \"many\"))))";

const GADT: &str = "(data (Expr t) (Lit : (-> Int (Expr Int))) (BoolE : (-> Bool (Expr Bool))) \
    (Add : (-> (Expr Int) (Expr Int) (Expr Int))) \
    (If : (forall (a) (-> (Expr Bool) (Expr a) (Expr a) (Expr a)))))\n\
    (def eval : (forall (t) (-> (Expr t) t)) (fn (e) (match e ((Lit n) n) ((BoolE b) b) \
    ((Add x y) (+ (eval x) (eval y))) ((If c a b) (if (eval c) (eval a) (eval b))))))";

#[test]
fn matches_compile_to_valid_decision_trees() {
    let p = lowered(
        PATS,
        "(Cons (describe (Nil)) (Cons (show (greet \"hi\")) (Cons (digit 3) (Nil))))",
    );
    let (_, d) = fun(&p, "describe");
    assert!(
        d.blocks
            .iter()
            .any(|b| matches!(b.term, Term::SwitchTag { .. }))
    );
    let (_, g) = fun(&p, "greet");
    assert!(
        ops(g)
            .iter()
            .any(|o| matches!(o, Op::Prim { prim: Prim::Eq, .. }))
    );
    let (_, n) = fun(&p, "digit");
    assert!(
        n.blocks
            .iter()
            .any(|b| matches!(&b.term, Term::SwitchInt { arms, .. } if arms.len() == 2))
    );
}

#[test]
fn gadt_matches_compile() {
    let p = lowered(GADT, "(eval (Add (Lit 1) (Lit 2)))");
    fun(&p, "eval");
}

#[test]
fn matches_in_value_position_join() {
    let p = lowered(PATS, "(+ 1 (match (Nil) ((Nil) 1) ((Cons x _) x)))");
    assert!(
        p.funs[p.entry as usize]
            .blocks
            .iter()
            .any(|b| b.params.len() == 1)
    );
}

fn code_ops(p: &Program) -> Vec<CodeOp> {
    p.funs
        .iter()
        .flat_map(|f| f.blocks.iter().flat_map(|b| b.stmts.iter()))
        .filter_map(|s| match s {
            Stmt::Let(_, Op::Code { op, .. }) => Some(op.clone()),
            _ => None,
        })
        .collect()
}

#[test]
fn quotes_build_code() {
    let p = lowered("(def inc (fn (x) (+ x 1)))", "(quote (fn (y) (inc y)))");
    let ops = code_ops(&p);
    for want in [CodeOp::Fresh, CodeOp::Var, CodeOp::App, CodeOp::Lam] {
        assert!(ops.contains(&want), "{want:?} missing from {ops:?}");
    }
    assert!(matches!(&p.code_refs[..], [CodeRef::Term { name, .. }] if name == "inc"));
}

#[test]
fn splices_inside_quotes_are_stage_zero_code() {
    let p = lowered(
        "(def two (quote 2))",
        "(quote (+ (splice two) (splice two)))",
    );
    // The splices read the CAF `two` (a Global) and become children of the App codes.
    assert!(p.funs.iter().any(|f| f.blocks.iter().any(|b| {
        b.stmts
            .iter()
            .any(|s| matches!(s, Stmt::Let(_, Op::Global(_))))
    })));
    assert!(code_ops(&p).contains(&CodeOp::Builtin("+".into())));
}

#[test]
fn open_code_and_patterns() {
    let defs = "(data (List a) (Nil) (Cons a (List a)))\n\
                (def head-or (fn (d) (quote (fn (xs) (match xs ((Cons h _) h) ((Nil) (splice d)))))))";
    let p = lowered(defs, "(head-or (quote 0))");
    let ops = code_ops(&p);
    assert!(ops.iter().any(|o| matches!(o, CodeOp::PCtor(_))));
    assert!(
        ops.contains(&CodeOp::PBind)
            && ops.contains(&CodeOp::PWild)
            && ops.contains(&CodeOp::Match)
    );
}

#[test]
fn nested_quotes_and_runtime_quotes_are_refused() {
    let (c, h) = setup("", "(quote (quote 1))");
    assert!(matches!(
        lower(&c, &h),
        Err(LowerError::Unsupported {
            what: "nested quotation",
            ..
        })
    ));
    let (c, h) = setup("", "(quote 1)");
    let col = collect(&c, &h).unwrap();
    assert!(matches!(
        lower_collected(
            &col,
            &h,
            LowerOptions {
                allow_quote: false,
                specialize: false
            }
        ),
        Err(LowerError::QuoteAtRuntime { .. })
    ));
}

#[test]
fn programs_carry_the_prelude_constructor_ids() {
    let p = lowered("(data (List a) (Nil) (Cons a (List a)))", "(Cons 1 (Nil))");
    assert_eq!(p.prelude.len(), alang_lower::PRELUDE_CTORS.len());
    for (i, name) in alang_lower::PRELUDE_CTORS.iter().enumerate() {
        let c = &p.ctors[p.prelude[i] as usize];
        assert_eq!(c.name, *name);
        // NetError's constructors are in the net group (N4 plan A4), after the main group's,
        // and TlsError's in the tls group (N6 plan A8), last.
        let group = if i < alang_lower::PreludeCtor::Refused as usize {
            alang_store::prelude_hash()
        } else if i < alang_lower::PreludeCtor::TlsNet as usize {
            alang_store::net_prelude_hash()
        } else {
            alang_store::tls_prelude_hash()
        };
        assert_eq!(c.ty.0, group, "{name}");
    }
    assert_eq!(alang_lower::PRELUDE_CTORS.len(), 28);
    assert_eq!(alang_lower::PreludeCtor::Handshake as usize + 1, 28);
    // User constructors keep the ids they had before the prelude existed.
    assert_eq!(p.ctors[0].name, "Nil");
    assert_eq!(p.ctors[1].name, "Cons");
}

fn codebase(src: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(src).unwrap();
    c
}

fn lower_in(cb: &Codebase, expr: &str) -> Program {
    let p = lower(cb, &convert_expr(cb, expr)).unwrap();
    p.validate().unwrap_or_else(|e| panic!("{e}\n{p:#?}"));
    p
}

/// The stored body of the definition `name`.
fn term_body(cb: &Codebase, name: &str) -> alang_store::HCore {
    let (h, i) = cb.eval_context().unwrap().resolver().term(name).unwrap();
    cb.term_group(&h).unwrap()[i as usize].body.clone()
}

fn fun_named<'p>(p: &'p Program, name: &str) -> &'p Fun {
    fun(p, name).1
}

/// The HIR node kinds of `f`'s marks, in order, as `Debug` heads.
fn mark_kinds(body: &alang_store::HCore, f: &Fun) -> Vec<String> {
    let nodes = body.preorder();
    f.blocks
        .iter()
        .flat_map(|b| b.marks.iter())
        .map(|m| {
            format!("{:?}", nodes[m.node as usize])
                .split([' ', '('])
                .next()
                .unwrap()
                .to_string()
        })
        .collect()
}

#[test]
fn every_statement_of_a_definition_has_an_origin() {
    let p = lowered("(def f (fn (x) (if (< x 1) (+ x 1) (* x 2))))", "(f 3)");
    let f = fun_named(&p, "f");
    for b in &f.blocks {
        assert_eq!(b.origins.len(), b.stmts.len() + 1);
        // Block-entry decs may have none; every Let and terminator has one.
        for (s, o) in b.stmts.iter().zip(&b.origins) {
            if matches!(s, Stmt::Let(..)) {
                assert_ne!(*o, NO_NODE, "{s:?}");
            }
        }
        assert_ne!(*b.origins.last().unwrap(), NO_NODE);
    }
}

/// The nodes of `body` a run evaluates, as `preorder` indices, sorted: every node but the
/// definition's leading lambdas (the function itself) and quoted code (data), whose splices
/// are evaluated.
fn evaluated(body: &alang_store::HCore) -> Vec<u32> {
    use alang_store::HCore;
    fn walk(e: &HCore, quoted: bool, out: &mut Vec<*const HCore>) {
        if !quoted || matches!(e, HCore::Splice(_)) {
            out.push(e);
        }
        match e {
            HCore::Ctor { args, .. } => args.iter().for_each(|a| walk(a, quoted, out)),
            HCore::App(f, a) => [f, a].into_iter().for_each(|x| walk(x, quoted, out)),
            HCore::Lam { body, .. } => walk(body, quoted, out),
            HCore::Let { value, body, .. } => {
                [value, body].into_iter().for_each(|x| walk(x, quoted, out))
            }
            HCore::If(a, b, c) => [a, b, c].into_iter().for_each(|x| walk(x, quoted, out)),
            HCore::Match { scrut, arms, .. } => {
                walk(scrut, quoted, out);
                arms.iter().for_each(|(_, b)| walk(b, quoted, out));
            }
            HCore::LetRec { binds, body } => {
                binds.iter().for_each(|b| walk(&b.value, quoted, out));
                walk(body, quoted, out);
            }
            HCore::Quote(b) => walk(b, true, out),
            HCore::Splice(b) => walk(b, false, out),
            HCore::Handle {
                body, clauses, ret, ..
            } => {
                walk(body, quoted, out);
                clauses.iter().for_each(|c| walk(c, quoted, out));
                ret.iter().for_each(|r| walk(r, quoted, out));
            }
            _ => {}
        }
    }
    let mut inner = body;
    while let HCore::Lam { body, .. } = inner {
        inner = body;
    }
    let mut out = Vec::new();
    walk(inner, false, &mut out);
    let index: std::collections::HashMap<*const HCore, u32> = body
        .preorder()
        .into_iter()
        .enumerate()
        .map(|(i, e)| (e as *const HCore, i as u32))
        .collect();
    let mut ids: Vec<u32> = out.iter().map(|e| index[e]).collect();
    ids.sort();
    ids
}

/// The nodes marked in the functions lowered from the definition `name`, sorted.
fn marked_nodes(cb: &Codebase, p: &Program, name: &str) -> Vec<u32> {
    let key = cb.eval_context().unwrap().resolver().term(name).unwrap();
    let mut ids: Vec<u32> = p
        .funs
        .iter()
        .filter(|f| f.origin == Some(key))
        .flat_map(|f| f.blocks.iter().flat_map(|b| &b.marks))
        .map(|m| m.node)
        .collect();
    ids.sort();
    ids.dedup();
    ids
}

#[test]
fn every_expression_node_is_marked_where_it_begins() {
    let cb = codebase("(def g (fn (a b) a))\n(def h (fn (n) n))\n(def f (fn (x y) (g x (h y))))");
    let p = lower_in(&cb, "(f 1 2)");
    let f = fun_named(&p, "f");
    let marks: Vec<_> = f
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(b, bl)| bl.marks.iter().map(move |m| (b, m.pc, m.node, m.body)))
        .collect();
    // 0, 1 the lambdas (the function itself); 2 (g x (h y)), the body; 3 (g x); 4 g; 5 x;
    // 6 (h y); 7 h; 8 y. Nothing runs before the call to h, so all begin at one point, outer
    // node first.
    let pc = marks[0].1;
    assert_eq!(
        marks,
        [2, 3, 4, 5, 6, 7, 8].map(|n| (0, pc, n, n == 2)),
        "{marks:?}"
    );
}

#[test]
fn every_evaluated_node_of_lambdas_matches_handles_quotes_and_letrecs_is_marked() {
    // `parity`'s letrec: its members' lambdas (a two-parameter one too), a member's call (its head
    // is called directly, never lowered as a value) and the members' bodies.
    let defs = format!(
        "{STATE}{RUN}\n(data (List a) (Nil) (Cons a (List a)))\n(def two (quote 2))\n\
         (def ret (fn (s) (handle (get) (get (k) (k s)) (put (v k) (k unit)) (return (x) (+ x 1)))))\n\
         (def k (fn (xs) (let ((add (fn (a b) (+ a b))) (q (quote (+ (splice two) 1)))) \
         (match xs ((Cons h _) (if (< h 0) (add h 1) ((fn (z) z) h))) \
         ((Nil) (let ((u (run 0)) (r (ret 0))) 0))))))\n\
         (def parity (fn (n) (letrec ((ev (fn (m) (if (< m 1) 0 (od (- m 1))))) \
         (od (fn (m) (if (< m 1) 1 (add2 (ev (- m 1)) 0)))) (add2 (fn (a b) (+ a b)))) \
         (ev n))))"
    );
    let cb = codebase(&defs);
    let p = lower_in(&cb, "(+ (k (Cons 1 (Nil))) (parity 3))");
    for name in ["k", "run", "ret", "parity"] {
        let body = term_body(&cb, name);
        assert_eq!(marked_nodes(&cb, &p, name), evaluated(&body), "{name}");
    }
}

#[test]
fn marks_follow_evaluation_and_only_the_body_is_a_body() {
    let src = "(def f (fn (x y) (let ((z (+ x y))) (if (< z 0) (g z) (match z (0 1) (_ (g (g z))))))))\n(def g (fn (n) n))";
    let cb = codebase(src);
    let p = lower_in(&cb, "(f 1 2)");
    let f = fun_named(&p, "f");
    let body = term_body(&cb, "f");
    assert_eq!(
        mark_kinds(&body, f),
        // body (the let) is one mark with body = true; then (+ x y) with its inner (+ x), +, x
        // and y; if; (< z 0) and its parts; (g z), g, z; match, z; arm 0's 1; (g (g z)), g and
        // the inner (g z), g, z.
        [
            "Let", "App", "App", "Builtin", "Var", "Var", "If", "App", "App", "Builtin", "Var",
            "Lit", "App", "Ref", "Var", "Match", "Var", "Lit", "App", "Ref", "App", "Ref", "Var"
        ]
    );
    assert!(f.blocks[0].marks[0].body);
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.marks)
            .skip(1)
            .all(|m| !m.body)
    );
    // The entry (f 1 2) is marked too: its body (merged with the spine's mark), the inner
    // (f 1), f, 1 and 2.
    let entry = &p.funs[p.entry as usize];
    assert_eq!(entry.blocks.iter().map(|b| b.marks.len()).sum::<usize>(), 5);
}

#[test]
fn binders_name_params_lets_and_arm_variables() {
    let src =
        "(data T (A Int Int))\n(def f (fn (x) (let ((y x)) (match (A y 2) ((A p q) (+ p q))))))";
    let cb = codebase(src);
    let p = lower_in(&cb, "(f 1)");
    let f = fun_named(&p, "f");
    let sites: Vec<(u32, u32)> = f.binders.iter().map(|(_, b)| (b.arm, b.index)).collect();
    // x (Lam), y (Let), p and q (arm 0, binders 0 and 1).
    assert_eq!(sites, [(0, 0), (0, 0), (0, 0), (0, 1)]);
}

#[test]
fn a_lambda_function_names_its_captured_binders() {
    // Leading lambdas are the definition's own parameters, so the closure must be nested.
    let cb = codebase("(def f (fn (x) (let ((k (fn (y) (+ x y)))) (k 1))))");
    let p = lower_in(&cb, "(f 2)");
    let lam = p.funs.iter().find(|f| f.name.starts_with("f/fn")).unwrap();
    // Nodes: 0 Lam x, 1 Let k, 2 Lam y. The capture of x (bound first) names node 0; y names 2.
    let nodes: Vec<u32> = lam.binders.iter().map(|(_, b)| b.node).collect();
    assert_eq!(nodes, [0, 2]);
}

#[test]
fn a_letrec_makes_no_closure_that_captures_a_member() {
    // LR1 (spec §6 AM2): every group closure holds the group's outer captures (just `k`), never
    // a member, and a call to a sibling is direct.
    let cb = codebase("(def f (fn (k) (letrec ((a (fn (n) (b n))) (b (fn (n) (+ n k)))) a)))");
    let p = lower_in(&cb, "((f 1) 2)");
    let ids: Vec<FunId> = p
        .funs
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name.starts_with("f/rec"))
        .map(|(i, _)| i as FunId)
        .collect();
    assert_eq!(
        ids.len(),
        2,
        "{:?}",
        p.funs.iter().map(|f| &f.name).collect::<Vec<_>>()
    );
    let (a, b) = (ids[0], ids[1]);
    for f in &p.funs {
        for o in ops(f) {
            if let Op::MakeClosure { captured, .. } = o {
                assert!(captured.len() <= 1, "{}: {o:?}", f.name);
            }
        }
    }
    let fa = &p.funs[a as usize];
    assert_eq!(fa.params.len(), 2);
    assert!(
        fa.blocks.iter().any(|bl| matches!(
            &bl.term,
            Term::TailCall { fun, args } if *fun == b && args.len() == 2
        )),
        "{fa:#?}"
    );
    // `f` returns `a` re-made over the group closure's capture.
    let f = fun_named(&p, "f");
    assert!(ops(f).iter().any(|o| matches!(
        o,
        Op::MakeClosure { fun, captured } if *fun == a && captured.len() == 1
    )));
    // No closure of `f` or of a member captures a member's closure.
    let group: Vec<&Fun> = p
        .funs
        .iter()
        .filter(|g| g.name == "f" || g.name.starts_with("f/rec"))
        .collect();
    for g in &group {
        let members: Vec<Var> = g
            .blocks
            .iter()
            .flat_map(|bl| bl.stmts.iter())
            .filter_map(|s| match s {
                Stmt::Let(v, Op::MakeClosure { fun, .. }) if ids.contains(fun) => Some(*v),
                _ => None,
            })
            .collect();
        for o in ops(g) {
            if let Op::MakeClosure { captured, .. } = o {
                assert!(
                    captured.iter().all(|v| !members.contains(v)),
                    "{}: {o:?}",
                    g.name
                );
            }
        }
    }
    // No binder names a member: the closure a member's slot holds may be another member's.
    let node = term_body(&cb, "f")
        .preorder()
        .iter()
        .position(|e| matches!(e, alang_store::HCore::LetRec { .. }))
        .unwrap() as u32;
    for g in &group {
        assert!(
            g.binders.iter().all(|(_, b)| b.node != node),
            "{}: {:?}",
            g.name,
            g.binders
        );
    }
}

#[test]
fn a_lambda_inside_a_letrec_member_has_no_binder_naming_a_member() {
    // As for the members' own functions: a lambda (`f/fn…`) inside a member that captures a
    // member's closure names no binder after the group.
    let cb = codebase(
        "(def f (fn (k) (letrec ((a (fn (n) (b n))) \
         (b (fn (n) (let ((h (fn (y) (+ y (a k))))) (h n))))) a)))",
    );
    let p = lower_in(&cb, "((f 1) 2)");
    let node = term_body(&cb, "f")
        .preorder()
        .iter()
        .position(|e| matches!(e, alang_store::HCore::LetRec { .. }))
        .unwrap() as u32;
    let funs: Vec<&Fun> = p
        .funs
        .iter()
        .filter(|g| g.name.starts_with("f/rec") || g.name.starts_with("f/fn"))
        .collect();
    let names: Vec<&String> = funs.iter().map(|g| &g.name).collect();
    assert_eq!(
        funs.iter().filter(|g| g.name.starts_with("f/fn")).count(),
        1,
        "{names:?}"
    );
    for g in funs {
        // The lambda names its parameter `y` (and its other captures) at least.
        assert!(!g.binders.is_empty(), "{}", g.name);
        assert!(
            g.binders.iter().all(|(_, b)| b.node != node),
            "{}: {:?}",
            g.name,
            g.binders
        );
    }
}

#[test]
fn a_letrec_member_loads_only_the_captures_it_uses() {
    let cb = codebase(
        "(def f (fn (k m) (letrec ((a (fn (n) (b (+ n k)))) (b (fn (n) (+ n m)))) (a 1))))",
    );
    let p = lower_in(&cb, "(f 1 2)");
    let fields = |name: &str| {
        // Members' functions are reserved in binding order, so `a`'s is the first `f/rec` one.
        let g = p
            .funs
            .iter()
            .filter(|g| g.name.starts_with("f/rec"))
            .nth(if name == "a" { 0 } else { 1 })
            .unwrap();
        ops(g)
            .iter()
            .filter_map(|o| match o {
                Op::Field { index, .. } => Some(*index),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    // The group holds k (field 1) and m (field 0), in increasing de Bruijn order.
    assert_eq!(fields("a"), [1]);
    assert_eq!(fields("b"), [0]);
}

#[test]
fn program_members_record_functions_and_cafs() {
    let p = lowered("(def k 5)\n(def f (fn (x y) x))", "(f k 1)");
    let kinds: Vec<&Lowered> = p.members.values().collect();
    assert!(
        kinds
            .iter()
            .any(|l| matches!(l, Lowered::Fun { arity: 2, .. }))
    );
    assert!(kinds.iter().any(|l| matches!(l, Lowered::Caf(_))));
}

#[test]
fn lowered_code_is_unchanged_apart_from_debug_information() {
    // The emitter reads only params/stmts/term/vars; pin a small program's exact statements.
    let p = lowered("(def f (fn (x) (+ x 1)))", "(f 2)");
    let f = fun_named(&p, "f");
    assert_eq!(f.blocks.len(), 1);
    // x and the constant are borrowed by `+` and dead after it, so RC insertion decs them
    // (`dec` is a no-op on immediates).
    assert_eq!(
        f.blocks[0].stmts,
        [
            Stmt::Let(1, Op::Const(Const::Int(1))),
            Stmt::Let(2, Op::prim(Prim::Add, vec![0, 1])),
            Stmt::Dec(0),
            Stmt::Dec(1),
        ]
    );
    assert_eq!(f.blocks[0].term, Term::Ret(2));
}

/// `expr` checked and converted against `cb`.
fn convert_expr(cb: &Codebase, expr: &str) -> HDef {
    let cx = cb.eval_context().unwrap();
    let d = check_expr(cx.env(), &parse_expr(expr).unwrap()).unwrap();
    cx.convert(&d).unwrap()
}

#[test]
fn an_extension_keeps_every_existing_id() {
    let cb = codebase(
        "(data T (A) (B Int))\n(def f (fn (x) (B x)))\n(def k (+ 1 1))\n(data U (C))\n\
         (def g (fn (t) (match t ((A) (C)) ((B _) (C)))))",
    );
    let base = lower_in(&cb, "(f k)");
    let entry = convert_expr(&cb, "(g (f k))");
    let col = collect(&cb, &entry).unwrap();
    let ext = lower_extension(
        &base,
        &col,
        &entry,
        LowerOptions {
            allow_quote: true,
            specialize: false,
        },
    )
    .unwrap();
    assert_eq!(&ext.funs[..base.funs.len()], &base.funs[..]);
    assert_eq!(&ext.ctors[..base.ctors.len()], &base.ctors[..]);
    assert_eq!(&ext.globals[..base.globals.len()], &base.globals[..]);
    assert_eq!(ext.prelude, base.prelude);
    for (k, l) in &base.members {
        assert_eq!(ext.members.get(k), Some(l));
    }
    assert!(ext.members.len() > base.members.len());
    // `k` is shared, not lowered again; `U` is new, after the base's constructors.
    assert_eq!(base.globals.len(), 1);
    assert_eq!(ext.globals.len(), 1);
    assert!(ext.ctors[base.ctors.len()..].iter().any(|c| c.name == "C"));
    assert!(ext.entry as usize >= base.funs.len());
    ext.validate().unwrap_or_else(|e| panic!("{e}\n{ext:#?}"));
}

#[test]
fn an_extension_quoting_a_base_member_keeps_its_code_ref() {
    let cb = codebase("(def f (fn (x) (+ x 1)))\n(def q (quote (f 1)))");
    let base = lower_in(&cb, "q");
    let entry = convert_expr(&cb, "(quote (f 2))");
    // The base members are not in what the extension collected (as `prepare_extension` leaves it).
    let mut col = collect(&cb, &entry).unwrap();
    col.terms.retain(|k, _| !base.members.contains_key(k));
    let ext = lower_extension(
        &base,
        &col,
        &entry,
        LowerOptions {
            allow_quote: true,
            specialize: false,
        },
    )
    .unwrap();
    assert_eq!(&ext.code_refs[..], &base.code_refs[..]);
    ext.validate().unwrap_or_else(|e| panic!("{e}\n{ext:#?}"));
}

#[test]
fn an_extension_reuses_prelude_ids_and_keeps_empty_types() {
    let cb = codebase("(data Void)\n(def f (fn (x) (+ x 1)))");
    let void = cb.view("Void").unwrap().item.hash;
    let opts = LowerOptions {
        allow_quote: true,
        specialize: false,
    };
    // The base's table has `Void` (no constructors, so the Program records nothing for it).
    let base_entry = convert_expr(&cb, "(f 2)");
    let mut col = collect(&cb, &base_entry).unwrap();
    col.add_data(&cb, void).unwrap();
    let base = lower_collected(&col, &base_entry, opts).unwrap();
    // `Some` is used only by the extension; `Void` is in its table again.
    let entry = convert_expr(&cb, "(Some (f 1))");
    let mut col = collect(&cb, &entry).unwrap();
    col.add_data(&cb, void).unwrap();
    let ext = lower_extension(&base, &col, &entry, opts).unwrap();
    assert_eq!(&ext.funs[..base.funs.len()], &base.funs[..]);
    assert_eq!(&ext.globals[..base.globals.len()], &base.globals[..]);
    assert_eq!(ext.ctors, base.ctors);
    assert_eq!(ext.prelude, base.prelude);
    let some = base.prelude[PreludeCtor::Some as usize];
    let built = ext.funs[ext.entry as usize]
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .any(|s| matches!(s, Stmt::Let(_, Op::Alloc { ctor, .. }) if *ctor == some));
    assert!(built, "{:#?}", ext.funs[ext.entry as usize]);
    ext.validate().unwrap_or_else(|e| panic!("{e}\n{ext:#?}"));
}

const STATE: &str = "(effect (State s) (get : (-> s)) (put : (-> s Unit)))\n";
const RUN: &str =
    "(def run (fn (s) (handle (put (+ (get) 1)) (put (v k) (k unit)) (get (k) (k s)))))";

fn performs(f: &Fun) -> Vec<(u32, usize)> {
    ops(f)
        .into_iter()
        .filter_map(|o| match o {
            Op::Perform { index, args, .. } => Some((*index, args.len())),
            _ => None,
        })
        .collect()
}

#[test]
fn a_handle_is_one_statement_over_closures() {
    let p = lowered(&format!("{STATE}{RUN}"), "(run 1)");
    let (_, f) = fun(&p, "run");
    let hs: Vec<&Op> = ops(f)
        .into_iter()
        .filter(|o| matches!(o, Op::Handle { .. }))
        .collect();
    assert_eq!(hs.len(), 1);
    let Op::Handle {
        effect,
        clauses,
        ret,
        ..
    } = hs[0]
    else {
        unreachable!()
    };
    let e = &p.effects[*effect as usize];
    assert_eq!(e.name, "State");
    assert_eq!(e.ops, [("get".to_string(), 0), ("put".to_string(), 1)]);
    assert_eq!(clauses.len(), 2);
    assert!(ret.is_none());
    // The body performs inline: get with no argument, then put with one.
    let body = p
        .funs
        .iter()
        .find(|g| g.def == "run" && !performs(g).is_empty())
        .unwrap();
    assert_eq!(performs(body), [(0, 0), (1, 1)]);
    // A clause is called through %apply{n + 1}.
    for m in [1u32, 2] {
        let a = &p.funs[p.applies[&m] as usize];
        assert_eq!(a.params.len(), m as usize + 1, "%apply{m}");
    }
}

#[test]
fn an_operation_used_as_a_value_is_a_curry_wrapper_that_performs() {
    let p = lowered(
        &format!("{STATE}(def p put)"),
        "(handle (p 3) (get (k) (k 0)) (put (v k) (k unit)))",
    );
    let w = p
        .funs
        .iter()
        .find(|f| f.name == "State.put/curry0")
        .expect("a wrapper");
    assert_eq!(performs(w), [(1, 1)]);
    assert!(w.origin.is_none() && w.def.is_empty());
}

#[test]
fn a_zero_argument_operation_wrapper_drops_its_unit() {
    let p = lowered(
        &format!("{STATE}(def g get)"),
        "(handle (g) (get (k) (k 0)) (put (v k) (k unit)))",
    );
    let w = p
        .funs
        .iter()
        .find(|f| f.name == "State.get/curry0")
        .expect("a wrapper");
    assert_eq!(performs(w), [(0, 0)]);
    let x = w.params[1];
    assert!(
        w.blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|s| *s == Stmt::Dec(x)),
        "{w:#?}"
    );
}

#[test]
fn a_return_clause_is_a_closure() {
    let p = lowered(
        STATE,
        "(handle 1 (get (k) (k 0)) (put (v k) (k unit)) (return (x) (+ x 1)))",
    );
    let (_, f) = fun(&p, "expr");
    assert!(
        ops(f)
            .iter()
            .any(|o| matches!(o, Op::Handle { ret: Some(_), .. }))
    );
}

#[test]
fn a_frame_paused_inside_perform_owns_what_a_call_would() {
    let p = lowered(
        &format!("{STATE}(def f (fn (x) (let ((y (get))) (+ x y))))"),
        "(handle (f 1) (get (k) (k 2)) (put (v k) (k unit)))",
    );
    let (_, f) = fun(&p, "f");
    let live = liveness(f);
    let (b, j) = f
        .blocks
        .iter()
        .enumerate()
        .find_map(|(b, bl)| {
            bl.stmts
                .iter()
                .position(|s| matches!(s, Stmt::Let(_, Op::Perform { .. })))
                .map(|j| (b, j))
        })
        .unwrap();
    let Stmt::Let(y, _) = f.blocks[b].stmts[j] else {
        unreachable!()
    };
    let owned = owned_at(f, &live, b as BlockId, j + 1);
    assert!(owned.contains(&f.params[0]), "x is still owned: {owned:?}");
    assert!(
        !owned.contains(&y),
        "the perform's result is not defined yet"
    );
}

#[test]
fn handles_are_marked_where_they_begin() {
    let (c, h) = setup(&format!("{STATE}{RUN}"), "(run 1)");
    let p = lower(&c, &h).unwrap();
    let (gh, gi) = c.eval_context().unwrap().resolver().term("run").unwrap();
    let m = c.source_map(&gh, gi).unwrap();
    let marked: Vec<String> = p
        .funs
        .iter()
        .filter(|f| f.origin == Some((gh, gi)))
        .flat_map(|f| f.blocks.iter().flat_map(|b| &b.marks))
        .map(|mk| m.path(mk.node).to_string())
        .collect();
    assert!(marked.iter().any(|p| p == "run/body/fn-body"), "{marked:?}");
    assert!(
        marked
            .iter()
            .any(|p| p == "run/body/fn-body/clause[1]/clause-body"),
        "{marked:?}"
    );
    // Every stop of the handler program is marked somewhere (as `srcmap.rs` checks the corpus).
    let nodes: std::collections::HashSet<u32> = p
        .funs
        .iter()
        .filter(|f| f.origin == Some((gh, gi)))
        .flat_map(|f| f.blocks.iter().flat_map(|b| &b.marks))
        .map(|mk| mk.node)
        .collect();
    let stops: Vec<u32> = (0..m.len() as u32).filter(|n| m.is_stop(*n)).collect();
    assert!(stops.len() > 3, "{stops:?}");
    for n in stops {
        assert!(nodes.contains(&n), "stop {n} ({}) has no mark", m.path(n));
    }
}

#[test]
fn an_extension_keeps_the_base_effects_and_appends_new_ones() {
    let cb = codebase(&format!(
        "{STATE}{RUN}\n(effect Ask (ask : (-> Int)))\n(effect Two (two : (-> Int Int Int)))"
    ));
    let base = lower_in(&cb, "(run 1)");
    let entry = convert_expr(
        &cb,
        "(+ (handle (ask) (ask (k) (k 1))) (handle (two 1 2) (two (a b k) (k (+ a b)))))",
    );
    let mut col = collect(&cb, &entry).unwrap();
    col.terms.retain(|k, _| !base.members.contains_key(k));
    let ext = lower_extension(
        &base,
        &col,
        &entry,
        LowerOptions {
            allow_quote: true,
            specialize: false,
        },
    )
    .unwrap();
    assert_eq!(&ext.effects[..base.effects.len()], &base.effects[..]);
    for (m, f) in &base.applies {
        assert_eq!(ext.applies.get(m), Some(f), "%apply{m}");
    }
    let names: Vec<&str> = ext.effects[base.effects.len()..]
        .iter()
        .map(|e| e.name.as_str())
        .collect();
    assert_eq!(names.len(), 2, "{names:?}");
    assert!(
        names.contains(&"Ask") && names.contains(&"Two"),
        "{names:?}"
    );
    assert!(
        ext.applies.contains_key(&3),
        "two's clause takes 3 arguments"
    );
    ext.validate().unwrap_or_else(|e| panic!("{e}\n{ext:#?}"));
}

#[test]
fn validation_checks_the_new_operations() {
    let mut p = lowered(&format!("{STATE}{RUN}"), "(run 1)");
    let fi = p
        .funs
        .iter()
        .position(|f| ops(f).iter().any(|o| matches!(o, Op::Perform { .. })))
        .unwrap();
    for b in &mut p.funs[fi].blocks {
        for s in &mut b.stmts {
            if let Stmt::Let(_, Op::Perform { index, .. }) = s {
                *index = 7;
            }
        }
    }
    assert!(
        p.validate().unwrap_err().contains("operation"),
        "an out-of-range operation is refused"
    );
}

#[test]
fn handle_inside_quote_is_refused() {
    let (c, h) = setup(
        "(effect Ask (ask : (-> Int)))",
        "(quote (handle (ask) (ask (k) (k 1))))",
    );
    let e = lower(&c, &h).unwrap_err();
    assert!(
        matches!(e, LowerError::Unsupported { what, .. } if what.contains("handle")),
        "{e:?}"
    );
}

#[test]
fn a_bare_operation_inside_quote_is_refused() {
    let (c, h) = setup("(effect Ask (ask : (-> Int)))", "(quote (ask))");
    let e = lower(&c, &h).unwrap_err();
    assert!(
        matches!(e, LowerError::Unsupported { what, .. } if what.contains("operation")),
        "{e:?}"
    );
}

#[test]
fn term_member_finds_a_current_definition() {
    let (c, _) = setup(LIST, "two");
    let (h, i) = Source::term_member(&c, "len").unwrap().unwrap();
    assert_eq!(Source::term_name(&c, &h, i).unwrap(), "len");
    assert_eq!(Source::term_member(&c, "nothing").unwrap(), None);
}

const CANON: &str = "(data (L a) (N) (C a (L a)))
     (def bag-items (fn (b) (match b ((Bag xs) xs))))
     (data Bag (canonical-via bag-items) (Bag (L Int)))
     (def wr-items (let ((f (fn (w) (match w ((Wr n) n))))) f))
     (data Wr (canonical-via wr-items) (Wr Int))
     (def mk-gv (fn (n) (Gv n)))
     (def gv-n (fn (g) (match g ((Gv n) n))))
     (data Gv (generate-via mk-gv) (canonical-via gv-n) (Gv Int))";

fn canon_of<'p>(p: &'p Program, ctor: &str) -> &'p CanonInfo {
    let id = p.ctors.iter().position(|c| c.name == ctor).unwrap();
    let k = p.ctor_canon[id].unwrap_or_else(|| panic!("{ctor} has a canonical function"));
    &p.canon[k as usize]
}

#[test]
fn canonical_types_get_a_function_per_constructor() {
    let p = lowered(CANON, "(eq (Bag (N)) (Bag (N)))");
    let bag = canon_of(&p, "Bag");
    assert_eq!(bag.via, None);
    // bag-items is a 1-ary function: it is used directly.
    assert_eq!(fun(&p, "bag-items").0, bag.fun);
    assert_eq!(p.ctor_canon.len(), p.ctors.len());
    // The list's constructors have none.
    let n = p.ctors.iter().position(|c| c.name == "N").unwrap();
    assert_eq!(p.ctor_canon[n], None);
    // A program without canonical types has an empty table (the unchanged fast path).
    let plain = lowered("(data T (A))", "(eq (A) (A))");
    assert!(plain.ctor_canon.is_empty() && plain.canon.is_empty());
}

#[test]
fn a_caf_canonical_function_gets_a_one_argument_wrapper() {
    let p = lowered(CANON, "(eq (Wr 1) (Wr 1))");
    let wr = canon_of(&p, "Wr");
    let (id, f) = fun(&p, "canon%Wr");
    assert_eq!(wr.fun, id);
    assert_eq!(f.params.len(), 1);
    // A type the entry never mentions is still not in the table.
    assert!(!p.ctors.iter().any(|c| c.name == "Bag"));
}

#[test]
fn the_canonical_table_records_the_generate_via_name() {
    let p = lowered(CANON, "(eq (Gv 1) (Gv 2))");
    let gv = canon_of(&p, "Gv");
    assert_eq!(gv.via.as_deref(), Some("mk-gv"));
    assert_eq!(fun(&p, "gv-n").0, gv.fun);
}

#[test]
fn an_extension_appends_canonical_entries() {
    let cb = codebase(CANON);
    let base = lower_in(&cb, "(eq (Bag (N)) (Bag (N)))");
    let entry = convert_expr(&cb, "(eq (Wr 1) (Wr 2))");
    let mut col = collect(&cb, &entry).unwrap();
    col.terms.retain(|k, _| !base.members.contains_key(k));
    let ext = lower_extension(
        &base,
        &col,
        &entry,
        LowerOptions {
            allow_quote: true,
            specialize: false,
        },
    )
    .unwrap();
    ext.validate().unwrap_or_else(|e| panic!("{e}\n{ext:#?}"));
    assert_eq!(&ext.canon[..base.canon.len()], &base.canon[..]);
    assert_eq!(
        &ext.ctor_canon[..base.ctor_canon.len()],
        &base.ctor_canon[..]
    );
    assert_eq!(ext.ctor_canon.len(), ext.ctors.len());
    assert_eq!(canon_of(&ext, "Bag"), canon_of(&base, "Bag"));
    assert_eq!(canon_of(&ext, "Wr").fun, fun(&ext, "canon%Wr").0);
}

#[test]
fn applied_members_get_one_argument_functions() {
    let cb = codebase(&format!(
        "{CANON}\n(def mk-wr (let ((f (fn (n) (Wr n)))) f))"
    ));
    let entry = convert_expr(&cb, "0");
    let mut col = collect(&cb, &entry).unwrap();
    let member = |n: &str| Source::term_member(&cb, n).unwrap().unwrap();
    let (gv, wr) = (member("mk-gv"), member("mk-wr"));
    col.add_applied(&cb, gv).unwrap();
    col.add_applied(&cb, wr).unwrap();
    let p = lower_collected(
        &col,
        &entry,
        LowerOptions {
            allow_quote: true,
            specialize: false,
        },
    )
    .unwrap();
    p.validate().unwrap_or_else(|e| panic!("{e}\n{p:#?}"));
    assert_eq!(p.applied[&gv], fun(&p, "mk-gv").0);
    let (id, f) = fun(&p, "applied%mk-wr");
    assert_eq!((p.applied[&wr], f.params.len()), (id, 1));
}

/// The codebase, with its definitions' names hidden from `term_member`.
struct NoMembers<'a>(&'a Codebase);

impl Source for NoMembers<'_> {
    fn term_group(&self, h: &alang_store::Hash) -> Result<Vec<HDef>, alang_syntax::Diagnostic> {
        Source::term_group(self.0, h)
    }
    fn data_group(
        &self,
        h: &alang_store::Hash,
    ) -> Result<Vec<alang_store::HData>, alang_syntax::Diagnostic> {
        Source::data_group(self.0, h)
    }
    fn term_name(&self, h: &alang_store::Hash, i: u32) -> Result<String, alang_syntax::Diagnostic> {
        Source::term_name(self.0, h, i)
    }
    fn data_name(&self, h: &alang_store::Hash, i: u32) -> Result<String, alang_syntax::Diagnostic> {
        Source::data_name(self.0, h, i)
    }
    fn effect(
        &self,
        h: &alang_store::Hash,
    ) -> Result<(String, Vec<(String, u32)>), alang_syntax::Diagnostic> {
        Source::effect(self.0, h)
    }
    fn term_member(
        &self,
        _: &str,
    ) -> Result<Option<(alang_store::Hash, u32)>, alang_syntax::Diagnostic> {
        Ok(None)
    }
}

#[test]
fn an_unbound_canonical_function_is_refused() {
    let cb = codebase(CANON);
    let entry = convert_expr(&cb, "(eq (Bag (N)) (Bag (N)))");
    let d = collect(&NoMembers(&cb), &entry).unwrap_err();
    assert_eq!(d.code, "lower.via_unbound");
    assert!(
        d.message.contains("`bag-items`") && d.message.contains("`Bag`"),
        "{d:?}"
    );
    assert!(
        d.hint.as_deref().is_some_and(|h| h.contains("bag-items")),
        "{d:?}"
    );
}

/// The codebase, with no member serving an old version of a type as its canonical function
/// (as when every old version of it is gone).
struct NoOldVia<'a>(&'a Codebase);

impl Source for NoOldVia<'_> {
    fn term_group(&self, h: &alang_store::Hash) -> Result<Vec<HDef>, alang_syntax::Diagnostic> {
        Source::term_group(self.0, h)
    }
    fn data_group(
        &self,
        h: &alang_store::Hash,
    ) -> Result<Vec<alang_store::HData>, alang_syntax::Diagnostic> {
        Source::data_group(self.0, h)
    }
    fn term_name(&self, h: &alang_store::Hash, i: u32) -> Result<String, alang_syntax::Diagnostic> {
        Source::term_name(self.0, h, i)
    }
    fn data_name(&self, h: &alang_store::Hash, i: u32) -> Result<String, alang_syntax::Diagnostic> {
        Source::data_name(self.0, h, i)
    }
    fn effect(
        &self,
        h: &alang_store::Hash,
    ) -> Result<(String, Vec<(String, u32)>), alang_syntax::Diagnostic> {
        Source::effect(self.0, h)
    }
    fn term_member(
        &self,
        name: &str,
    ) -> Result<Option<(alang_store::Hash, u32)>, alang_syntax::Diagnostic> {
        Source::term_member(self.0, name)
    }
    fn canonical_member(
        &self,
        name: &str,
        data: (alang_store::Hash, u32),
    ) -> Result<Option<(alang_store::Hash, u32)>, alang_syntax::Diagnostic> {
        let current = Source::canonical_member(self.0, name, data)?;
        Ok(current.filter(|_| {
            !Source::data_name(self.0, &data.0, data.1)
                .unwrap()
                .contains('#')
        }))
    }
}

/// Stale code holding an old version of a type whose canonical function no member serves any
/// more is refused rather than run with the current function, which takes the new type.
#[test]
fn an_old_version_without_its_canonical_function_is_refused() {
    let mut cb = codebase(
        "(def t-id (fn (t) (match t ((A n) n) (_ 0))))
         (data T (canonical-via t-id) (A Int) (B))
         (def h (fn (x) (eq (B) (A x))))",
    );
    cb.update("T", "(data T (canonical-via t-id) (E) (A Int))")
        .unwrap();
    let entry = convert_expr(&cb, "(h 5)");
    let d = collect(&NoOldVia(&cb), &entry).unwrap_err();
    assert_eq!(d.code, "lower.via_stale", "{d:?}");
    assert!(
        d.message.contains("is an old version of `T`, used by code in todo; its canonical-via `t-id` now takes the new `T`"),
        "{d:?}"
    );
    assert!(d.message.starts_with("`T#"), "{d:?}");
    assert_eq!(
        d.hint.as_deref(),
        Some("fix the definitions in todo that use the old `T`, or update `T` back")
    );
    // The real codebase still has the old function.
    collect(&cb, &entry).unwrap();
}

#[test]
fn a_canonical_function_reaching_another_canonical_type_collects_both() {
    // `a-view` builds a `B`, from another group, which has its own canonical-via.
    let p = lowered(
        "(def b-n (fn (b) (match b ((B n) n))))
         (data B (canonical-via b-n) (B Int))
         (def a-view (fn (a) (match a ((A n) (B n)))))
         (data A (canonical-via a-view) (A Int))",
        "(eq (A 1) (A 1))",
    );
    assert_eq!(canon_of(&p, "A").fun, fun(&p, "a-view").0);
    assert_eq!(canon_of(&p, "B").fun, fun(&p, "b-n").0);
    assert_ne!(canon_of(&p, "A").ty.0, canon_of(&p, "B").ty.0);
}

#[test]
fn an_extension_of_a_program_without_canonical_types_fills_the_table() {
    let cb = codebase(&format!("(data T (A))\n{CANON}"));
    let base = lower_in(&cb, "(eq (A) (A))");
    assert!(base.ctor_canon.is_empty());
    let entry = convert_expr(&cb, "(eq (Wr 1) (Wr 2))");
    let mut col = collect(&cb, &entry).unwrap();
    col.terms.retain(|k, _| !base.members.contains_key(k));
    let ext = lower_extension(
        &base,
        &col,
        &entry,
        LowerOptions {
            allow_quote: true,
            specialize: false,
        },
    )
    .unwrap();
    ext.validate().unwrap_or_else(|e| panic!("{e}\n{ext:#?}"));
    assert_eq!(ext.ctor_canon.len(), ext.ctors.len());
    assert!(
        ext.ctor_canon[..base.ctors.len()]
            .iter()
            .all(Option::is_none)
    );
    assert_eq!(canon_of(&ext, "Wr").fun, fun(&ext, "canon%Wr").0);
}

fn elems(p: &Program, name: &str, prim: Prim) -> Vec<Elem> {
    let (_, f) = fun(p, name);
    ops(f)
        .iter()
        .filter_map(|o| match o {
            Op::Prim { prim: q, elem, .. } if *q == prim => Some(*elem),
            _ => None,
        })
        .collect()
}

/// P3: a direct array-get/array-set! site records what its element type says about the layout.
#[test]
fn array_sites_record_their_element_type() {
    let p = lowered(
        "(def sb (fn (a) (array-set! 0 false a)))\n\
         (def gi (fn (a) (+ 1 (array-get 0 a))))\n(def sc (fn (a) (array-set! 0 #\\x a)))\n\
         (def gs (fn (a) (string-append \"\" (array-get 0 a))))\n\
         (def sa (fn (a) (array-set! 0 (array-new 1 true) a)))\n\
         (def gp (fn (a i) (array-get i a)))\n(def sp (fn (a x) (array-set! 0 x a)))\n\
         (def gb2 (fn (a) (if (array-get 0 a) 1 0)))\n\
         (def su (fn (a) (array-set! 0 unit a)))\n\
         (def gf (fn (a) ((array-get 0 a) 1)))\n\
         (def go (fn (a) (match (array-get 0 a) ((Some n) n) ((None) 0))))\n\
         (def gc (fn (a) (char->int (array-get 0 a))))",
        "(let ((b (array-new 1 true)) (x (gb2 b)) (y (sb b)) (z (gi (array-new 1 0))) \
           (w (sc (array-new 1 #\\y))) (v (gs (array-new 1 \"s\"))) (u (sa (array-new 1 (array-new 1 false)))) \
           (t (gp b 0)) (s (sp b true)) (r (su (array-new 1 unit))) \
           (q (gf (array-new 1 (fn (n) (+ n 1))))) (o (go (array-new 1 (Some 2)))) \
           (k (gc (array-new 1 #\\z)))) unit)",
    );
    assert_eq!(elems(&p, "su", Prim::ArraySet), [Elem::Imm]);
    assert_eq!(elems(&p, "gf", Prim::ArrayGet), [Elem::Word]);
    assert_eq!(elems(&p, "go", Prim::ArrayGet), [Elem::Word]);
    assert_eq!(elems(&p, "gb2", Prim::ArrayGet), [Elem::Bool]);
    assert_eq!(elems(&p, "sb", Prim::ArraySet), [Elem::Bool]);
    assert_eq!(elems(&p, "gi", Prim::ArrayGet), [Elem::Imm]);
    assert_eq!(elems(&p, "sc", Prim::ArraySet), [Elem::Char]);
    assert_eq!(elems(&p, "gc", Prim::ArrayGet), [Elem::Char]);
    assert_eq!(elems(&p, "gs", Prim::ArrayGet), [Elem::Word]);
    assert_eq!(elems(&p, "sa", Prim::ArraySet), [Elem::Word]);
    assert_eq!(elems(&p, "gp", Prim::ArrayGet), [Elem::Any]);
    assert_eq!(elems(&p, "sp", Prim::ArraySet), [Elem::Any]);
}

/// P3: `Elem::of` reads the element type from `inst[0]`, which holds only while the
/// `array-get` and `array-set!` schemes quantify exactly one type variable.
#[test]
fn array_access_schemes_quantify_only_the_element_type() {
    let env = alang_types::Env::new();
    for name in ["array-get", "array-set!"] {
        assert_eq!(env.builtins[name].vars.len(), 1, "{name}");
    }
}

/// P3: a let-generalised local function's site is polymorphic, so it stays `Any` even though
/// every use instantiates it. `g` is used at an `(Array Bool)` and an `(Array Int)`, which
/// type-checks only because the `let` generalises it.
#[test]
fn a_let_polymorphic_local_site_stays_any() {
    let p = lowered(
        "(def h (fn (b c) (let ((g (fn (a) (array-get 0 a)))) (Pair (g b) (g c)))))",
        "(h (array-new 1 true) (array-new 1 0))",
    );
    assert_eq!(elems(&p, "h/fn1", Prim::ArrayGet), [Elem::Any]);
    assert_eq!(elems(&p, "h", Prim::ArrayGet), []);
}

/// P3: a curried array prim (its `/curryK` wrapper) and every other prim stay `Any`.
#[test]
fn wrappers_and_other_prims_have_no_element_type() {
    let p = lowered(
        "",
        "(let ((a (array-new 2 true)) (g (array-get 0))) (Pair (g a) (+ 1 2)))",
    );
    let mut wrapped = false;
    for f in &p.funs {
        for o in ops(f) {
            if let Op::Prim { prim, elem, .. } = o {
                let wrapper = f.name.contains("/curry");
                wrapped |= wrapper && *prim == Prim::ArrayGet;
                assert!(
                    *elem == Elem::Any
                        || (!wrapper && matches!(prim, Prim::ArrayGet | Prim::ArraySet)),
                    "{} {prim:?} {elem:?}",
                    f.name
                );
            }
        }
    }
    assert!(wrapped, "no array-get wrapper was lowered");
}

/// `lowered` with element-class specialisation on (P4, native builds).
fn lowered_spec(defs: &str, expr: &str) -> Program {
    lowered_with(defs, expr, true)
}

fn lowered_with(defs: &str, expr: &str, specialize: bool) -> Program {
    let (c, h) = setup(defs, expr);
    let col = collect(&c, &h).unwrap();
    let p = lower_collected(
        &col,
        &h,
        LowerOptions {
            allow_quote: false,
            specialize,
        },
    )
    .unwrap();
    p.validate().unwrap_or_else(|e| panic!("{e}\n{p:#?}"));
    p
}

/// Every function named `name` (a definition's generic function and its clones), with its id.
fn funs_named<'p>(p: &'p Program, name: &str) -> Vec<(FunId, &'p Fun)> {
    p.funs
        .iter()
        .enumerate()
        .filter(|(_, f)| f.name == name)
        .map(|(i, f)| (i as FunId, f))
        .collect()
}

fn fun_elems(f: &Fun, prim: Prim) -> Vec<Elem> {
    ops(f)
        .iter()
        .filter_map(|o| match o {
            Op::Prim { prim: q, elem, .. } if *q == prim => Some(*elem),
            _ => None,
        })
        .collect()
}

/// The functions `f` calls directly (`Call` and `TailCall`).
fn callees(f: &Fun) -> Vec<FunId> {
    let mut out: Vec<FunId> = ops(f)
        .iter()
        .filter_map(|o| match o {
            Op::Call { fun, .. } => Some(*fun),
            _ => None,
        })
        .collect();
    for b in &f.blocks {
        if let Term::TailCall { fun, .. } = &b.term {
            out.push(*fun);
        }
    }
    out
}

const PG: &str =
    "(def pg : (forall (a) (-> (Array a) Int (! [st exn div] a))) (fn (a i) (array-get i a)))";

const PG_USES: &str = "(let ((b (pg (array-new 1 true) 0)) (n (pg (array-new 1 1) 0)) \
     (c (pg (array-new 1 #\\a) 0)) (s (pg (array-new 1 \"s\") 0)) (m (pg (array-new 1 2) 0))) unit)";

fn sorted_elems(fs: &[(FunId, &Fun)], prim: Prim) -> Vec<String> {
    let mut v: Vec<String> = fs
        .iter()
        .flat_map(|(_, f)| fun_elems(f, prim))
        .map(|e| format!("{e:?}"))
        .collect();
    v.sort();
    v
}

/// P4 §4.3: a direct saturated call gets the clone for its element class; two calls of one
/// class share it.
#[test]
fn polymorphic_array_functions_are_cloned_per_element_class() {
    let p = lowered_spec(PG, PG_USES);
    let pgs = funs_named(&p, "pg");
    assert_eq!(pgs.len(), 5, "generic + Bool, Imm, Char, Word");
    assert_eq!(
        sorted_elems(&pgs, Prim::ArrayGet),
        ["Any", "Bool", "Char", "Imm", "Word"]
    );
    // Clones keep the member's def and origin; `members` keeps the generic function.
    let generic = pgs
        .iter()
        .find(|(_, f)| fun_elems(f, Prim::ArrayGet) == [Elem::Any])
        .unwrap();
    for (_, f) in &pgs {
        assert_eq!(f.def, generic.1.def);
        assert_eq!(f.origin, generic.1.origin);
    }
    assert!(
        p.members
            .values()
            .any(|l| matches!(l, Lowered::Fun { id, .. } if *id == generic.0))
    );
}

/// P4 §4.2: `outer` reaches an array site of `cnt` through its scheme variable, so a Bool call
/// of `outer` clones both; `cnt`'s recursive call in its Bool clone finds that clone.
#[test]
fn specialisation_is_transitive_and_recursion_reuses_the_clone() {
    let p = lowered_spec(
        "(def cnt : (forall (a) (-> (Array a) Int Int (! [st exn div] Int))) \
           (fn (a i n) (if (>= i n) 0 (+ (cnt a (+ i 1) n) (if (eq (show (array-get i a)) \"\") 0 1)))))\n\
         (def outer : (forall (b) (-> (Array b) (! [st exn div] Int))) (fn (a) (cnt a 0 (array-length a))))",
        "(outer (array-new 3 true))",
    );
    let cnts = funs_named(&p, "cnt");
    assert_eq!(cnts.len(), 2, "generic + Bool");
    assert_eq!(funs_named(&p, "outer").len(), 2, "generic + Bool");
    let (bool_id, bool_cnt) = cnts
        .iter()
        .find(|(_, f)| fun_elems(f, Prim::ArrayGet) == [Elem::Bool])
        .unwrap();
    let (generic_id, generic_cnt) = cnts
        .iter()
        .find(|(_, f)| fun_elems(f, Prim::ArrayGet) == [Elem::Any])
        .unwrap();
    assert_eq!(callees(bool_cnt), [*bool_id]);
    assert_eq!(callees(generic_cnt), [*generic_id]);
    // The Bool `outer` calls the Bool `cnt`.
    assert!(
        funs_named(&p, "outer")
            .iter()
            .any(|(_, f)| callees(f) == [*bool_id])
    );
}

/// P4 §4.3: a partial application (its curry wrapper) and a member used as a value stay
/// generic.
#[test]
fn partial_and_value_uses_stay_generic() {
    let p = lowered_spec(
        &format!("{PG}\n(def app1 (fn (f) (f (array-new 1 true) 0)))"),
        "(let ((f (pg (array-new 1 true))) (x (f 0)) (y (app1 pg))) unit)",
    );
    let pgs = funs_named(&p, "pg");
    assert_eq!(pgs.len(), 1);
    assert_eq!(fun_elems(pgs[0].1, Prim::ArrayGet), [Elem::Any]);
}

/// P4 §4.3: past 8 clones of a member, calls use its generic function.
#[test]
fn the_clone_cap_falls_back_to_generic() {
    let vals = ["true", "1", "#\\a", "\"s\""];
    let mut binds = String::new();
    for (i, x) in vals.iter().enumerate() {
        for (j, y) in vals.iter().enumerate() {
            binds.push_str(&format!(
                "(u{i}{j} (pg2 (array-new 1 {x}) (array-new 1 {y}))) "
            ));
        }
    }
    let p = lowered_spec(
        "(def pg2 : (forall (a b) (-> (Array a) (Array b) (! [st exn div] Unit))) \
           (fn (x y) (let ((u (array-get 0 x)) (v (array-get 0 y))) unit)))",
        &format!("(let ({binds}) unit)"),
    );
    let pg2s = funs_named(&p, "pg2");
    assert_eq!(pg2s.len(), 1 + 8);
    // Calls past the cap use the generic function.
    let generic = pg2s
        .iter()
        .find(|(_, f)| fun_elems(f, Prim::ArrayGet) == [Elem::Any, Elem::Any])
        .unwrap()
        .0;
    assert!(
        p.funs.iter().any(|f| callees(f).contains(&generic)),
        "no call of the generic pg2"
    );
}

/// P4 §4.1: in a clone, a let-generalised local function's site is still `Any` (its element
/// type is the local's own parameter), while the clone's own site has its class.
#[test]
fn local_generalised_functions_stay_any() {
    let p = lowered_spec(
        "(def h (fn (b c) (let ((g (fn (a) (array-get 0 a)))) (Pair (g b) (array-get 0 c)))))",
        "(h (array-new 1 true) (array-new 1 0))",
    );
    let hs = funs_named(&p, "h");
    assert_eq!(hs.len(), 2, "generic + Imm");
    assert_eq!(
        sorted_elems(&hs, Prim::ArrayGet),
        ["Any", "Imm"],
        "the clone's own site"
    );
    let locals: Vec<&Fun> = p
        .funs
        .iter()
        .filter(|f| f.name.starts_with("h/fn"))
        .collect();
    assert_eq!(locals.len(), 2, "the generic's and the clone's lambda");
    for f in locals {
        assert_eq!(fun_elems(f, Prim::ArrayGet), [Elem::Any], "{}", f.name);
    }
}

/// P4 §4.3: without `specialize`, nothing is cloned, and the Low IR is what `lower` makes.
#[test]
fn without_specialize_nothing_is_cloned() {
    let p = lowered_with(PG, PG_USES, false);
    let pgs = funs_named(&p, "pg");
    assert_eq!(pgs.len(), 1);
    assert_eq!(fun_elems(pgs[0].1, Prim::ArrayGet), [Elem::Any]);
    let (c, h) = setup(PG, PG_USES);
    assert_eq!(p, lower(&c, &h).unwrap());
}

/// P4 §4.2: an unannotated definition's self-reference is monomorphic (its `inst` is empty);
/// its clone's recursive call still finds the clone.
#[test]
fn unannotated_self_recursion_reuses_the_clone() {
    let p = lowered_spec(
        "(def cnt (fn (a i n) (if (>= i n) 0 \
           (+ (cnt a (+ i 1) n) (if (eq (show (array-get i a)) \"\") 0 1)))))",
        "(cnt (array-new 3 true) 0 3)",
    );
    let cnts = funs_named(&p, "cnt");
    assert_eq!(cnts.len(), 2, "generic + Bool");
    let (bool_id, bool_cnt) = cnts
        .iter()
        .find(|(_, f)| fun_elems(f, Prim::ArrayGet) == [Elem::Bool])
        .unwrap();
    assert_eq!(callees(bool_cnt), [*bool_id]);
}

/// P4 §4.2: a site in a non-generalised local lambda decides its definition's clones, and the
/// lambda is lowered under the clone's classes.
#[test]
fn a_site_in_a_local_lambda_is_specialised() {
    let p = lowered_spec(
        "(def lg (fn (a) (let ((f (fn (i) (array-get i a)))) (f 0))))",
        "(lg (array-new 1 true))",
    );
    assert_eq!(funs_named(&p, "lg").len(), 2, "generic + Bool");
    let mut sites: Vec<String> = p
        .funs
        .iter()
        .filter(|f| f.name.starts_with("lg/fn"))
        .flat_map(|f| fun_elems(f, Prim::ArrayGet))
        .map(|e| format!("{e:?}"))
        .collect();
    sites.sort();
    assert_eq!(sites, ["Any", "Bool"]);
}

/// P4 §4.1: a Unit element (also the finalizer's default) is `Imm`.
#[test]
fn a_unit_array_gets_the_imm_clone() {
    let p = lowered_spec(PG, "(pg (array-new 1 unit) 0)");
    let pgs = funs_named(&p, "pg");
    assert_eq!(sorted_elems(&pgs, Prim::ArrayGet), ["Any", "Imm"]);
}

/// P4 §4.3: an extension (the debugger's) never clones, even when asked to.
#[test]
fn an_extension_never_specialises() {
    let cb = codebase(PG);
    let base = lower_in(&cb, "(pg (array-new 1 1) 0)");
    let entry = convert_expr(&cb, "(pg (array-new 1 true) 0)");
    let col = collect(&cb, &entry).unwrap();
    let ext = lower_extension(
        &base,
        &col,
        &entry,
        LowerOptions {
            allow_quote: true,
            specialize: true,
        },
    )
    .unwrap();
    ext.validate().unwrap_or_else(|e| panic!("{e}\n{ext:#?}"));
    assert_eq!(funs_named(&ext, "pg").len(), 1);
}
