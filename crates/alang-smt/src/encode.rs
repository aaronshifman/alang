//! The SMT-LIB2 encoding of a monomorphised [`Program`] (A7–A10, A22): datatypes, functions,
//! the generated `compare:`/`tag:`/`valid:` helpers and `|prop|`, as deterministic text.
//!
//! Expressions are printed by a [`Printer`] (a stack of binder names and a counter for locals),
//! which query construction reuses to build formulas over the same binders.
//!
//! The printer recurses over expressions, so [`encode`] (like `mono::property`) must run on a
//! thread with a [`crate::STACK`]-sized stack.

use std::collections::{BTreeSet, HashSet};
use std::fmt::Write as _;

use crate::mono::{DataId, DivOp, FunId, MExpr, MPat, MTy, Prim, Program};

/// Encoding options.
#[derive(Debug, Clone, Copy, Default)]
pub struct Options {
    /// A deliberately wrong encoding (`+` as `bvsub`), for the mismatch test (A22).
    #[doc(hidden)]
    pub sabotage: bool,
}

/// An encoded program.
#[derive(Debug, Clone)]
pub struct Encoded {
    /// Datatypes, functions, compare/tag/valid helpers and `|prop|`, in dependency order.
    pub decls: String,
    /// `|prop|`.
    pub entry: String,
    /// Each input's SMT sort text and, when its type holds a Char, its validity predicate
    /// (a symbol, applied as `(PRED x)`).
    pub inputs: Vec<(String, Option<String>)>,
    /// Per [`DataId`]: the mangled name of the data instance and of each of its constructors
    /// (in `MData::ctors` order), unquoted, as `Sexp` atoms hold them, for decoding.
    /// Instances that are not value sorts (`MData::sort == false`) are listed but never
    /// declared: callers must check `MData::sort` before naming one in a query.
    pub data_names: Vec<(String, Vec<String>)>,
    /// Per [`DataId`]: the instance's sort text, and its `valid:` predicate if any (for
    /// induction). Entries for instances that are not value sorts (`MData::sort == false`)
    /// name a datatype that is never declared: callers must check `MData::sort` first.
    pub sorts: Vec<(String, Option<String>)>,
    /// The symbol tables, for [`Encoded::printer`].
    names: Names,
    options: Options,
}

/// The symbol tables: every global name, mangled and deduplicated (A9).
#[derive(Debug, Clone)]
struct Names {
    /// Per DataId: the instance name (unquoted), its constructors and their selectors.
    datas: Vec<String>,
    ctors: Vec<Vec<String>>,
    selectors: Vec<Vec<Vec<String>>>,
    /// Per FunId, unquoted.
    funs: Vec<String>,
    /// Per DataId: whether the instance holds a Char (transitively).
    has_char: Vec<bool>,
}

/// `text` as a quoted SMT-LIB symbol, with `|` → `%7C` and `\` → `%5C` (A9).
pub fn symbol(text: &str) -> String {
    format!("|{}|", mangle(text))
}

fn mangle(text: &str) -> String {
    text.replace('|', "%7C").replace('\\', "%5C")
}

/// Hands out names that are unique after mangling: a clash gets `~2`, `~3`… (A9).
struct Alloc(HashSet<String>);

impl Alloc {
    fn fresh(&mut self, base: &str) -> String {
        let base = mangle(base);
        if self.0.insert(base.clone()) {
            return base;
        }
        (2..)
            .map(|n| format!("{base}~{n}"))
            .find(|n| self.0.insert(n.clone()))
            .expect("some suffix is free")
    }
}

const BV63: &str = "(_ BitVec 63)";
const BV21: &str = "(_ BitVec 21)";
const ZERO: &str = "(_ bv0 63)";
const ONE: &str = "(_ bv1 63)";
const M1: &str = "(_ bv9223372036854775807 63)";
const UNIT_SORT: &str = "|T:Unit|";
const UNIT: &str = "|unit|";
const VALID_CHAR: &str = "|valid:Char|";

/// The 63-bit literal for `n` (two's complement).
fn int_lit(n: i64) -> String {
    format!("(_ bv{} 63)", (n as u64) & ((1 << 63) - 1))
}

fn char_lit(c: char) -> String {
    format!("(_ bv{} 21)", c as u32)
}

/// `(and …)` of `parts`, `true` when empty.
fn and(parts: &[String]) -> String {
    match parts {
        [] => "true".into(),
        [one] => one.clone(),
        _ => format!("(and {})", parts.join(" ")),
    }
}

impl Names {
    fn new(p: &Program) -> Names {
        let mut a = Alloc(HashSet::new());
        for reserved in ["T:Unit", "unit", "prop"] {
            a.fresh(reserved);
        }
        let datas: Vec<String> = p
            .datas
            .iter()
            .map(|d| a.fresh(&format!("T:{}", d.display)))
            .collect();
        let mut ctors = Vec::new();
        let mut selectors = Vec::new();
        for (d, inst) in p.datas.iter().zip(&datas) {
            let mut cs = Vec::new();
            let mut ss = Vec::new();
            for c in &d.ctors {
                let cn = a.fresh(&format!("{inst}.{}", c.name));
                ss.push(
                    (0..c.fields.len())
                        .map(|k| a.fresh(&format!("{cn}.{k}")))
                        .collect(),
                );
                cs.push(cn);
            }
            ctors.push(cs);
            selectors.push(ss);
        }
        let funs = p
            .funs
            .iter()
            .map(|f| a.fresh(&format!("f:{}", f.display)))
            .collect();
        // Which instances hold a Char: a fixpoint over the fields.
        let mut has_char = vec![false; p.datas.len()];
        loop {
            let mut changed = false;
            for (d, data) in p.datas.iter().enumerate() {
                if has_char[d] {
                    continue;
                }
                let holds = data.ctors.iter().flat_map(|c| &c.fields).any(|t| match t {
                    MTy::Char => true,
                    MTy::Data(e) => has_char[*e],
                    _ => false,
                });
                if holds {
                    has_char[d] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        Names {
            datas,
            ctors,
            selectors,
            funs,
            has_char,
        }
    }

    fn sort(&self, t: &MTy) -> String {
        match t {
            MTy::Int => BV63.into(),
            MTy::Bool => "Bool".into(),
            MTy::Char => BV21.into(),
            MTy::Unit => UNIT_SORT.into(),
            MTy::Data(d) => symbol(&self.datas[*d]),
        }
    }

    fn valid(&self, t: &MTy) -> Option<String> {
        match t {
            MTy::Char => Some(VALID_CHAR.into()),
            MTy::Data(d) if self.has_char[*d] => Some(symbol(&format!("valid:{}", self.datas[*d]))),
            _ => None,
        }
    }

    fn compare_fn(&self, d: DataId) -> String {
        symbol(&format!("compare:{}", self.datas[d]))
    }

    fn tag_fn(&self, d: DataId) -> String {
        symbol(&format!("tag:{}", self.datas[d]))
    }

    fn ctor(&self, d: DataId, k: usize) -> String {
        symbol(&self.ctors[d][k])
    }

    fn selector(&self, d: DataId, k: usize, f: usize) -> String {
        symbol(&self.selectors[d][k][f])
    }

    fn tester(&self, d: DataId, k: usize, x: &str) -> String {
        format!("((_ is {}) {x})", self.ctor(d, k))
    }
}

/// `compare` of scalars or data `a` and `b` (atoms, or terms it may repeat) as an Int (A7).
fn compare_text(n: &Names, t: &MTy, a: &str, b: &str) -> String {
    match t {
        MTy::Int => format!("(ite (bvslt {a} {b}) {M1} (ite (= {a} {b}) {ZERO} {ONE}))"),
        MTy::Char => format!("(ite (bvult {a} {b}) {M1} (ite (= {a} {b}) {ZERO} {ONE}))"),
        MTy::Bool => format!("(ite (= {a} {b}) {ZERO} (ite {b} {M1} {ONE}))"),
        MTy::Unit => ZERO.into(),
        MTy::Data(d) => format!("({} {a} {b})", n.compare_fn(*d)),
    }
}

fn is_atom(s: &str) -> bool {
    !s.starts_with('(') || s.starts_with("(_ bv")
}

/// Prints expressions of one body: the names of the binders in scope (innermost last, so
/// `Var(i)` is `names[len - 1 - i]`) and a counter for fresh locals `|lK|`.
pub struct Printer<'a> {
    n: &'a Names,
    o: Options,
    names: Vec<String>,
    locals: usize,
    /// Functions called and data instances compared, so far.
    calls: BTreeSet<FunId>,
    compares: BTreeSet<DataId>,
}

impl<'a> Printer<'a> {
    fn new(n: &'a Names, o: Options, params: Vec<String>) -> Self {
        Printer {
            n,
            o,
            names: params,
            locals: 0,
            calls: BTreeSet::new(),
            compares: BTreeSet::new(),
        }
    }

    /// Brings a binder into scope (it becomes `Var(0)`).
    pub fn bind(&mut self, name: String) {
        self.names.push(name);
    }

    /// Drops the innermost `n` binders.
    pub fn unbind(&mut self, n: usize) {
        self.names.truncate(self.names.len() - n);
    }

    /// A fresh local, `|lK|`.
    pub fn local(&mut self) -> String {
        self.locals += 1;
        symbol(&format!("l{}", self.locals - 1))
    }

    /// `e` as an SMT term.
    pub fn expr(&mut self, e: &MExpr) -> String {
        let mut out = String::new();
        self.write(e, &mut out);
        out
    }

    /// A8: the condition for `pat` to match the term `s` (`true` when it always does).
    pub fn arm_test(&self, pat: &MPat, s: &str) -> String {
        let mut parts = Vec::new();
        self.tests(pat, s, &mut parts);
        and(&parts)
    }

    /// A8: `pat`'s binders against `s`, left to right, each a fresh local and its selector
    /// path. The caller binds them (in order) for the arm's body.
    pub fn arm_binders(&mut self, pat: &MPat, s: &str) -> Vec<(String, String)> {
        let mut paths = Vec::new();
        self.binder_paths(pat, s.to_string(), &mut paths);
        paths.into_iter().map(|path| (self.local(), path)).collect()
    }

    fn tests(&self, pat: &MPat, s: &str, out: &mut Vec<String>) {
        match pat {
            MPat::Wild | MPat::Bind | MPat::Unit => {}
            MPat::Int(n) => out.push(format!("(= {s} {})", int_lit(*n))),
            MPat::Bool(b) => out.push(format!("(= {s} {b})")),
            MPat::Char(c) => out.push(format!("(= {s} {})", char_lit(*c))),
            MPat::Ctor(d, k, subs) => {
                out.push(self.n.tester(*d, *k, s));
                for (f, sub) in subs.iter().enumerate() {
                    let path = format!("({} {s})", self.n.selector(*d, *k, f));
                    self.tests(sub, &path, out);
                }
            }
        }
    }

    fn binder_paths(&self, pat: &MPat, s: String, out: &mut Vec<String>) {
        match pat {
            MPat::Bind => out.push(s),
            MPat::Ctor(d, k, subs) => {
                for (f, sub) in subs.iter().enumerate() {
                    let path = format!("({} {s})", self.n.selector(*d, *k, f));
                    self.binder_paths(sub, path, out);
                }
            }
            _ => {}
        }
    }

    fn args(&mut self, head: &str, args: &[MExpr], out: &mut String) {
        if args.is_empty() {
            out.push_str(head);
            return;
        }
        out.push('(');
        out.push_str(head);
        for a in args {
            out.push(' ');
            self.write(a, out);
        }
        out.push(')');
    }

    fn write(&mut self, e: &MExpr, out: &mut String) {
        match e {
            MExpr::Int(n) => out.push_str(&int_lit(*n)),
            MExpr::Bool(b) => {
                let _ = write!(out, "{b}");
            }
            MExpr::Char(c) => out.push_str(&char_lit(*c)),
            MExpr::Unit => out.push_str(UNIT),
            MExpr::Var(i) => {
                let name = &self.names[self.names.len() - 1 - *i as usize];
                out.push_str(name);
            }
            MExpr::Call(f, args) => {
                self.calls.insert(*f);
                let head = symbol(&self.n.funs[*f]);
                self.args(&head, args, out);
            }
            MExpr::Prim(op, args) => {
                let head = match op {
                    Prim::Add if self.o.sabotage => "bvsub",
                    Prim::Add => "bvadd",
                    Prim::Sub => "bvsub",
                    Prim::Mul => "bvmul",
                    Prim::Lt => "bvslt",
                    Prim::Le => "bvsle",
                    Prim::Gt => "bvsgt",
                    Prim::Ge => "bvsge",
                    Prim::Not => "not",
                    Prim::CharToInt => "(_ zero_extend 42)",
                };
                self.args(head, args, out);
            }
            MExpr::Div(op, _, a, b) => {
                out.push_str(match op {
                    DivOp::Div => "(bvsdiv ",
                    DivOp::Rem => "(bvsrem ",
                });
                self.write(a, out);
                out.push(' ');
                self.write(b, out);
                out.push(')');
            }
            MExpr::Eq(_, a, b) => {
                out.push_str("(= ");
                self.write(a, out);
                out.push(' ');
                self.write(b, out);
                out.push(')');
            }
            MExpr::Compare(t, a, b) => {
                if let MTy::Data(d) = t {
                    self.compares.insert(*d);
                }
                let a = self.expr(a);
                let b = self.expr(b);
                let inline = matches!(t, MTy::Int | MTy::Char | MTy::Bool);
                let mut binds = Vec::new();
                let mut atom = |s: String, me: &mut Self| {
                    if !inline || is_atom(&s) {
                        s
                    } else {
                        let l = me.local();
                        binds.push(format!("({l} {s})"));
                        l
                    }
                };
                let a = atom(a, self);
                let b = atom(b, self);
                let body = compare_text(self.n, t, &a, &b);
                if binds.is_empty() {
                    out.push_str(&body);
                } else {
                    let _ = write!(out, "(let ({}) {body})", binds.join(" "));
                }
            }
            MExpr::Ctor(d, k, args) => {
                let head = self.n.ctor(*d, *k);
                self.args(&head, args, out);
            }
            MExpr::Let(_, v, body) => {
                let l = self.local();
                let _ = write!(out, "(let (({l} ");
                self.write(v, out);
                out.push_str(")) ");
                self.bind(l);
                self.write(body, out);
                self.unbind(1);
                out.push(')');
            }
            MExpr::If(c, t, f) => {
                out.push_str("(ite ");
                self.write(c, out);
                out.push(' ');
                self.write(t, out);
                out.push(' ');
                self.write(f, out);
                out.push(')');
            }
            MExpr::Match(_, scrut, arms) => {
                let s = self.local();
                let _ = write!(out, "(let (({s} ");
                self.write(scrut, out);
                out.push_str(")) ");
                let mut open = 0;
                for (i, (pat, rhs)) in arms.iter().enumerate() {
                    let test = self.arm_test(pat, &s);
                    let last = i + 1 == arms.len() || test == "true";
                    if !last {
                        let _ = write!(out, "(ite {test} ");
                        open += 1;
                    }
                    self.arm(pat, rhs, &s, out);
                    if last {
                        break;
                    }
                    out.push(' ');
                }
                out.push_str(&")".repeat(open + 1));
            }
        }
    }

    /// An arm's body with its binders let-bound.
    fn arm(&mut self, pat: &MPat, rhs: &MExpr, s: &str, out: &mut String) {
        let binds = self.arm_binders(pat, s);
        if binds.is_empty() {
            self.write(rhs, out);
            return;
        }
        let list: Vec<String> = binds.iter().map(|(n, p)| format!("({n} {p})")).collect();
        let _ = write!(out, "(let ({}) ", list.join(" "));
        let n = binds.len();
        for (name, _) in binds {
            self.bind(name);
        }
        self.write(rhs, out);
        self.unbind(n);
        out.push(')');
    }
}

impl Encoded {
    /// A printer for the body of function `fun` (None = the property body), with its
    /// parameters (`|p0|…`, or the inputs `|x0|…`) in scope.
    pub fn printer<'a>(&'a self, p: &'a Program, fun: Option<FunId>) -> Printer<'a> {
        let params = match fun {
            Some(f) => param_names("p", p.funs[f].params.len()),
            None => param_names("x", p.params.len()),
        };
        Printer::new(&self.names, self.options, params)
    }

    /// The SMT sort of `t`.
    pub fn sort(&self, t: &MTy) -> String {
        self.names.sort(t)
    }

    /// `t`'s validity predicate (A10), when it holds a Char.
    pub fn valid(&self, t: &MTy) -> Option<String> {
        self.names.valid(t)
    }
}

fn param_names(prefix: &str, n: usize) -> Vec<String> {
    (0..n).map(|i| symbol(&format!("{prefix}{i}"))).collect()
}

/// Strongly connected components of the graph on `0..n` (only nodes where `keep` holds), callee
/// first; each component sorted. `edges[v]` are `v`'s successors.
fn sccs(n: usize, edges: &[Vec<usize>], keep: &dyn Fn(usize) -> bool) -> Vec<Vec<usize>> {
    struct T<'e> {
        edges: &'e [Vec<usize>],
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on: Vec<bool>,
        stack: Vec<usize>,
        next: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(t: &mut T, v: usize) {
        t.index[v] = Some(t.next);
        t.low[v] = t.next;
        t.next += 1;
        t.stack.push(v);
        t.on[v] = true;
        for &w in &t.edges[v] {
            match t.index[w] {
                None => {
                    visit(t, w);
                    t.low[v] = t.low[v].min(t.low[w]);
                }
                Some(i) if t.on[w] => t.low[v] = t.low[v].min(i),
                Some(_) => {}
            }
        }
        if Some(t.low[v]) == t.index[v] {
            let mut c = Vec::new();
            loop {
                let w = t.stack.pop().expect("v is on the stack");
                t.on[w] = false;
                c.push(w);
                if w == v {
                    break;
                }
            }
            c.sort_unstable();
            t.out.push(c);
        }
    }
    let edges: Vec<Vec<usize>> = edges
        .iter()
        .map(|es| es.iter().copied().filter(|w| keep(*w)).collect())
        .collect();
    let mut t = T {
        edges: &edges,
        index: vec![None; n],
        low: vec![0; n],
        on: vec![false; n],
        stack: Vec::new(),
        next: 0,
        out: Vec::new(),
    };
    for v in 0..n {
        if keep(v) && t.index[v].is_none() {
            visit(&mut t, v);
        }
    }
    t.out
}

/// One definition in a (possibly recursive) group: name, `((x S)…)` text, result sort, body.
struct Def {
    name: String,
    params: String,
    ret: String,
    body: String,
}

/// Emits `defs` as one `define-fun`, `define-fun-rec` or `define-funs-rec`.
fn emit_group(out: &mut String, defs: &[Def], recursive: bool) {
    match defs {
        [d] => {
            let head = if recursive {
                "define-fun-rec"
            } else {
                "define-fun"
            };
            let _ = writeln!(
                out,
                "({head} {} ({}) {} {})",
                d.name, d.params, d.ret, d.body
            );
        }
        _ => {
            let sigs: Vec<String> = defs
                .iter()
                .map(|d| format!("({} ({}) {})", d.name, d.params, d.ret))
                .collect();
            let bodies: Vec<&str> = defs.iter().map(|d| d.body.as_str()).collect();
            let _ = writeln!(
                out,
                "(define-funs-rec ({}) ({}))",
                sigs.join(" "),
                bodies.join(" ")
            );
        }
    }
}

/// Whether component `c` is recursive: more than one member, or a self-edge.
fn recursive(c: &[usize], edges: &[Vec<usize>]) -> bool {
    c.len() > 1 || edges[c[0]].contains(&c[0])
}

/// `p` as SMT-LIB2 text (A7–A10). Recursive over expressions: run it on a thread with a
/// [`crate::STACK`]-sized stack.
pub fn encode(p: &Program, o: Options) -> Encoded {
    let n = Names::new(p);

    // Print every body first: it records the calls and compares each needs.
    let mut fun_edges = Vec::with_capacity(p.funs.len());
    let mut fun_bodies = Vec::with_capacity(p.funs.len());
    let mut compares = BTreeSet::new();
    for fun in &p.funs {
        let mut pr = Printer::new(&n, o, param_names("p", fun.params.len()));
        fun_bodies.push(pr.expr(&fun.body));
        compares.extend(pr.compares);
        fun_edges.push(pr.calls.into_iter().collect());
    }
    let mut pr = Printer::new(&n, o, param_names("x", p.params.len()));
    let prop_body = pr.expr(&p.body);
    compares.extend(pr.compares);

    // Data: value sorts only, by field references.
    let is_sort = |d: usize| p.datas[d].sort;
    let data_edges: Vec<Vec<usize>> = p
        .datas
        .iter()
        .map(|d| {
            let mut es: Vec<usize> = d
                .ctors
                .iter()
                .flat_map(|c| &c.fields)
                .filter_map(|t| match t {
                    MTy::Data(e) => Some(*e),
                    _ => None,
                })
                .collect();
            es.sort_unstable();
            es.dedup();
            es
        })
        .collect();
    let data_sccs = sccs(p.datas.len(), &data_edges, &is_sort);

    // Compares need the data they contain, transitively.
    let mut work: Vec<DataId> = compares.iter().copied().collect();
    while let Some(d) = work.pop() {
        for &e in &data_edges[d] {
            if compares.insert(e) {
                work.push(e);
            }
        }
    }

    let mut out = String::new();
    let _ = writeln!(out, "(declare-datatypes (({UNIT_SORT} 0)) ((({UNIT}))))");
    for c in &data_sccs {
        let heads: Vec<String> = c
            .iter()
            .map(|d| format!("({} 0)", symbol(&n.datas[*d])))
            .collect();
        let bodies: Vec<String> = c
            .iter()
            .map(|&d| {
                let ctors: Vec<String> = p.datas[d]
                    .ctors
                    .iter()
                    .enumerate()
                    .map(|(k, ct)| {
                        let mut s = format!("({}", n.ctor(d, k));
                        for (f, t) in ct.fields.iter().enumerate() {
                            let _ = write!(s, " ({} {})", n.selector(d, k, f), n.sort(t));
                        }
                        s.push(')');
                        s
                    })
                    .collect();
                format!("({})", ctors.join(" "))
            })
            .collect();
        let _ = writeln!(
            out,
            "(declare-datatypes ({}) ({}))",
            heads.join(" "),
            bodies.join(" ")
        );
    }

    // Char validity (A10).
    let mentions_char = p.params.contains(&MTy::Char)
        || p.funs.iter().any(|f| f.params.contains(&MTy::Char))
        || (0..p.datas.len()).any(|d| p.datas[d].sort && n.has_char[d]);
    if mentions_char {
        let _ = writeln!(
            out,
            "(define-fun {VALID_CHAR} ((|c| {BV21})) Bool (and (bvule |c| (_ bv1114111 21)) \
             (not (and (bvuge |c| (_ bv55296 21)) (bvule |c| (_ bv57343 21))))))"
        );
    }
    for c in &data_sccs {
        if !n.has_char[c[0]] {
            continue;
        }
        let defs: Vec<Def> = c
            .iter()
            .map(|&d| {
                let t = MTy::Data(d);
                let chain = ite_chain(&n, d, "|x|", |k| {
                    let parts: Vec<String> = p.datas[d].ctors[k]
                        .fields
                        .iter()
                        .enumerate()
                        .filter_map(|(f, ft)| {
                            n.valid(ft)
                                .map(|v| format!("({v} ({} |x|))", n.selector(d, k, f)))
                        })
                        .collect();
                    and(&parts)
                });
                Def {
                    name: n.valid(&t).expect("holds a Char"),
                    params: format!("(|x| {})", n.sort(&t)),
                    ret: "Bool".into(),
                    body: chain,
                }
            })
            .collect();
        emit_group(&mut out, &defs, recursive(c, &data_edges));
    }

    // tag: and compare: (A7).
    for c in &data_sccs {
        if !compares.contains(&c[0]) {
            continue;
        }
        for &d in c {
            let chain = ite_chain(&n, d, "|x|", |k| int_lit(p.datas[d].ctors[k].index as i64));
            let _ = writeln!(
                out,
                "(define-fun {} ((|x| {})) {BV63} {chain})",
                n.tag_fn(d),
                n.sort(&MTy::Data(d))
            );
        }
        let defs: Vec<Def> = c
            .iter()
            .map(|&d| {
                let same = ite_chain(&n, d, "|a|", |k| {
                    let fields = &p.datas[d].ctors[k].fields;
                    let mut rest = String::new();
                    for (f, ft) in fields.iter().enumerate().rev() {
                        let sel = n.selector(d, k, f);
                        let cmp =
                            compare_text(&n, ft, &format!("({sel} |a|)"), &format!("({sel} |b|)"));
                        rest = if rest.is_empty() {
                            cmp
                        } else {
                            let ck = format!("|c{f}|");
                            format!("(let (({ck} {cmp})) (ite (= {ck} {ZERO}) {rest} {ck}))")
                        };
                    }
                    if rest.is_empty() { ZERO.into() } else { rest }
                });
                let tag = n.tag_fn(d);
                Def {
                    name: n.compare_fn(d),
                    params: format!("(|a| {0}) (|b| {0})", n.sort(&MTy::Data(d))),
                    ret: BV63.into(),
                    body: format!(
                        "(let ((|ta| ({tag} |a|)) (|tb| ({tag} |b|))) \
                         (ite (= |ta| |tb|) {same} (ite (bvslt |ta| |tb|) {M1} {ONE})))"
                    ),
                }
            })
            .collect();
        emit_group(&mut out, &defs, recursive(c, &data_edges));
    }

    // Functions, callee first.
    for c in sccs(p.funs.len(), &fun_edges, &|_| true) {
        let defs: Vec<Def> = c
            .iter()
            .map(|&f| {
                let fun = &p.funs[f];
                Def {
                    name: symbol(&n.funs[f]),
                    params: typed_params("p", &fun.params, &n),
                    ret: n.sort(&fun.ret),
                    body: std::mem::take(&mut fun_bodies[f]),
                }
            })
            .collect();
        emit_group(&mut out, &defs, recursive(&c, &fun_edges));
    }

    let entry = symbol("prop");
    let _ = writeln!(
        out,
        "(define-fun {entry} ({}) {} {prop_body})",
        typed_params("x", &p.params, &n),
        n.sort(&p.ret)
    );

    Encoded {
        decls: out,
        entry,
        inputs: p.params.iter().map(|t| (n.sort(t), n.valid(t))).collect(),
        data_names: (0..p.datas.len())
            .map(|d| (n.datas[d].clone(), n.ctors[d].clone()))
            .collect(),
        sorts: (0..p.datas.len())
            .map(|d| (n.sort(&MTy::Data(d)), n.valid(&MTy::Data(d))))
            .collect(),
        names: n,
        options: o,
    }
}

/// `((|p0| S0) …)`'s inside for `params`.
fn typed_params(prefix: &str, params: &[MTy], n: &Names) -> String {
    params
        .iter()
        .enumerate()
        .map(|(i, t)| format!("({} {})", symbol(&format!("{prefix}{i}")), n.sort(t)))
        .collect::<Vec<_>>()
        .join(" ")
}

/// `(ite ((_ is C0) x) arm(0) (ite … arm(last)))` over instance `d`'s constructors.
fn ite_chain(n: &Names, d: DataId, x: &str, mut arm: impl FnMut(usize) -> String) -> String {
    let k = n.ctors[d].len();
    let mut s = arm(k - 1);
    for i in (0..k - 1).rev() {
        s = format!("(ite {} {} {s})", n.tester(d, i, x), arm(i));
    }
    s
}
