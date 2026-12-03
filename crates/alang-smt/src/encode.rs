//! The SMT-LIB2 encoding of a monomorphised [`Program`] (A7–A10, A22): datatypes, functions,
//! the generated `compare:`/`tag:`/`valid:` helpers and `|prop|`, as deterministic text.
//!
//! Expressions are printed by a [`Printer`] (a stack of binder names and a counter for locals),
//! which query construction reuses to build formulas over the same binders: its
//! [`Printer::let_in`] and [`Printer::match_chain`] take the body or arm printer as a callback.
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
    /// Datatypes, compare/tag/valid helpers, abstracted callees' `declare-fun`s (V6 A10),
    /// functions, the axioms and `|prop|`, in dependency order.
    pub decls: String,
    /// [`Encoded::decls`] with each recursive function group as `declare-fun`s (signatures
    /// only), for the definedness obligations (A1). `bvsdiv` by zero is total in SMT, so a
    /// recursive definition whose body divides by zero can be inconsistent (`f(0) = (not
    /// f(0))` via `1/0 = -1`), which would make every query over it vacuously `unsat`. Left
    /// uninterpreted, the obligations over-approximate, so they stay sound; once every site is
    /// safe the real definitions agree with the program. Non-recursive functions, datatypes,
    /// the structurally recursive compare/tag/valid helpers, abstracted callees, axioms and
    /// the entry are unchanged.
    pub opaque_decls: String,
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
    /// Each function's number of parameters, and the property's.
    fun_arity: Vec<usize>,
    prop_arity: usize,
    /// Per [`DataId`]: its value-sort data SCC (sorted), when that SCC is recursive.
    recursive_sccs: Vec<Option<Vec<DataId>>>,
}

/// A constructor's symbols, quoted.
#[derive(Debug, Clone)]
struct CtorSyms {
    /// Unquoted, for decoding.
    raw: String,
    sym: String,
    selectors: Vec<String>,
}

/// A data instance's symbols, quoted (A9).
#[derive(Debug, Clone)]
struct DataSyms {
    /// Unquoted, for decoding.
    raw: String,
    /// The sort.
    sym: String,
    ctors: Vec<CtorSyms>,
    /// `|valid:INST|` when the instance holds a Char, transitively (A10).
    valid: Option<String>,
    compare: String,
    tag: String,
}

/// The symbol tables: every global name, mangled and deduplicated (A9).
#[derive(Debug, Clone)]
struct Names {
    datas: Vec<DataSyms>,
    /// Per FunId, quoted.
    funs: Vec<String>,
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
    /// `base`, mangled, or with the first free `~N` suffix. Unquoted.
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
/// The 63-bit zero.
pub(crate) const ZERO: &str = "(_ bv0 63)";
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

/// Which instances hold a Char, transitively: a fixpoint over the fields.
fn holds_char(p: &Program) -> Vec<bool> {
    let mut has = vec![false; p.datas.len()];
    loop {
        let mut changed = false;
        for (d, data) in p.datas.iter().enumerate() {
            if has[d] {
                continue;
            }
            let holds = data.ctors.iter().flat_map(|c| &c.fields).any(|t| match t {
                MTy::Char => true,
                MTy::Data(e) => has[*e],
                _ => false,
            });
            if holds {
                has[d] = true;
                changed = true;
            }
        }
        if !changed {
            return has;
        }
    }
}

impl Names {
    fn new(p: &Program) -> Names {
        let mut a = Alloc(HashSet::new());
        for reserved in ["T:Unit", "unit", "prop"] {
            a.fresh(reserved);
        }
        let raws: Vec<String> = p
            .datas
            .iter()
            .map(|d| a.fresh(&format!("T:{}", d.display)))
            .collect();
        let has_char = holds_char(p);
        let datas = p
            .datas
            .iter()
            .zip(raws)
            .zip(has_char)
            .map(|((d, raw), has_char)| {
                let ctors = d
                    .ctors
                    .iter()
                    .map(|c| {
                        let craw = a.fresh(&format!("{raw}.{}", c.name));
                        let selectors = (0..c.fields.len())
                            .map(|k| format!("|{}|", a.fresh(&format!("{craw}.{k}"))))
                            .collect();
                        CtorSyms {
                            sym: format!("|{craw}|"),
                            raw: craw,
                            selectors,
                        }
                    })
                    .collect();
                // Helper names derive from the unique instance name under a prefix no data,
                // constructor or function name has, so they cannot clash.
                DataSyms {
                    sym: format!("|{raw}|"),
                    valid: has_char.then(|| format!("|valid:{raw}|")),
                    compare: format!("|compare:{raw}|"),
                    tag: format!("|tag:{raw}|"),
                    ctors,
                    raw,
                }
            })
            .collect();
        let funs = p
            .funs
            .iter()
            .map(|f| format!("|{}|", a.fresh(&format!("f:{}", f.display))))
            .collect();
        Names { datas, funs }
    }

    fn sort(&self, t: &MTy) -> String {
        match t {
            MTy::Int => BV63.into(),
            MTy::Bool => "Bool".into(),
            MTy::Char => BV21.into(),
            MTy::Unit => UNIT_SORT.into(),
            MTy::Data(d) => self.datas[*d].sym.clone(),
        }
    }

    fn valid(&self, t: &MTy) -> Option<String> {
        match t {
            MTy::Char => Some(VALID_CHAR.into()),
            MTy::Data(d) => self.datas[*d].valid.clone(),
            _ => None,
        }
    }

    fn ctor(&self, d: DataId, k: usize) -> &str {
        &self.datas[d].ctors[k].sym
    }

    /// Field `f` of constructor `k` of `d`, applied to `x`.
    fn select(&self, d: DataId, k: usize, f: usize, x: &str) -> String {
        format!("({} {x})", self.datas[d].ctors[k].selectors[f])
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
        MTy::Data(d) => format!("({} {a} {b})", n.datas[*d].compare),
    }
}

/// A term cheap and safe to repeat: a symbol or a literal.
fn is_atom(s: &str) -> bool {
    !s.starts_with('(') || s.starts_with("(_ bv")
}

/// The callback that prints an arm's right-hand side in [`Printer::match_chain`].
pub type ArmPrinter<'f, 'a> = dyn FnMut(&mut Printer<'a>, &MExpr, &mut String) + 'f;
/// The callback that prints a let's body in [`Printer::let_in`].
pub type BodyPrinter<'f, 'a> = dyn FnMut(&mut Printer<'a>, &mut String) + 'f;

/// Prints expressions of one body: the names of the binders in scope (innermost last, so
/// `Var(i)` is `names[len - 1 - i]`) and a counter for fresh locals `|lK|`.
#[derive(Debug)]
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

    /// Whether `pat` matches every value of its type: [`Printer::arm_test`] is `true`.
    pub fn irrefutable(&self, pat: &MPat) -> bool {
        match pat {
            MPat::Wild | MPat::Bind | MPat::Unit => true,
            MPat::Int(_) | MPat::Bool(_) | MPat::Char(_) => false,
            MPat::Ctor(d, _, subs) => {
                self.n.datas[*d].ctors.len() == 1 && subs.iter().all(|s| self.irrefutable(s))
            }
        }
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

    /// `(let ((|lK| v)) BODY)`, with `|lK|` bound as `Var(0)` while `body` prints BODY.
    pub fn let_in(&mut self, v: &MExpr, out: &mut String, body: &mut BodyPrinter<'_, 'a>) {
        let l = self.local();
        let _ = write!(out, "(let (({l} ");
        self.write(v, out);
        out.push_str(")) ");
        self.bind(l);
        body(self, out);
        self.unbind(1);
        out.push(')');
    }

    /// A8: the scrutinee let-bound to a fresh local (not a binder: `Var`s don't see it), then
    /// `(ite TEST_0 ARM_0 (ite … ARM_last))`. Each arm's pattern binders are let-bound and in
    /// scope while `rhs` prints its right-hand side. The last arm, and any irrefutable one,
    /// has no test; arms after an irrefutable one are unreachable and left out.
    pub fn match_chain(
        &mut self,
        scrut: &MExpr,
        arms: &[(MPat, MExpr)],
        out: &mut String,
        rhs: &mut ArmPrinter<'_, 'a>,
    ) {
        let s = self.local();
        let _ = write!(out, "(let (({s} ");
        self.write(scrut, out);
        out.push_str(")) ");
        let mut open = 0;
        for (i, (pat, e)) in arms.iter().enumerate() {
            let last = i + 1 == arms.len() || self.irrefutable(pat);
            if !last {
                let _ = write!(out, "(ite {} ", self.arm_test(pat, &s));
                open += 1;
            }
            let binds = self.arm_binders(pat, &s);
            if binds.is_empty() {
                rhs(self, e, out);
            } else {
                let list: Vec<String> = binds.iter().map(|(n, p)| format!("({n} {p})")).collect();
                let _ = write!(out, "(let ({}) ", list.join(" "));
                let k = binds.len();
                for (name, _) in binds {
                    self.bind(name);
                }
                rhs(self, e, out);
                self.unbind(k);
                out.push(')');
            }
            if last {
                break;
            }
            out.push(' ');
        }
        out.push_str(&")".repeat(open + 1));
    }

    fn tests(&self, pat: &MPat, s: &str, out: &mut Vec<String>) {
        match pat {
            MPat::Wild | MPat::Bind | MPat::Unit => {}
            MPat::Int(n) => out.push(format!("(= {s} {})", int_lit(*n))),
            MPat::Bool(b) => out.push(format!("(= {s} {b})")),
            MPat::Char(c) => out.push(format!("(= {s} {})", char_lit(*c))),
            MPat::Ctor(d, k, subs) => {
                // An instance's constructors are exhaustive, so a sole one needs no test.
                if self.n.datas[*d].ctors.len() > 1 {
                    out.push(self.n.tester(*d, *k, s));
                }
                for (f, sub) in subs.iter().enumerate() {
                    self.tests(sub, &self.n.select(*d, *k, f, s), out);
                }
            }
        }
    }

    fn binder_paths(&self, pat: &MPat, s: String, out: &mut Vec<String>) {
        match pat {
            MPat::Bind => out.push(s),
            MPat::Ctor(d, k, subs) => {
                for (f, sub) in subs.iter().enumerate() {
                    self.binder_paths(sub, self.n.select(*d, *k, f, &s), out);
                }
            }
            _ => {}
        }
    }

    /// `s` itself when it is an atom; else a fresh local, with its binding added to `binds`.
    pub(crate) fn operand(&mut self, s: String, binds: &mut Vec<String>) -> String {
        if is_atom(&s) {
            return s;
        }
        let l = self.local();
        binds.push(format!("({l} {s})"));
        l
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
                let n = self.n;
                self.args(&n.funs[*f], args, out);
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
                let head = match op {
                    DivOp::Div => "bvsdiv",
                    DivOp::Rem => "bvsrem",
                };
                self.binary(head, a, b, out);
            }
            // V5.1 item 1: its site's obligation keeps the Int a scalar value, below 2^21.
            MExpr::IntToChar(_, x) => self.args("(_ extract 20 0)", std::slice::from_ref(x), out),
            MExpr::Eq(_, a, b) => self.binary("=", a, b, out),
            MExpr::Compare(t, a, b) => {
                let a = self.expr(a);
                let b = self.expr(b);
                if let MTy::Data(d) = t {
                    self.compares.insert(*d);
                    out.push_str(&compare_text(self.n, t, &a, &b));
                    return;
                }
                // The inline scalar compares repeat their operands.
                let mut binds = Vec::new();
                let a = self.operand(a, &mut binds);
                let b = self.operand(b, &mut binds);
                let body = compare_text(self.n, t, &a, &b);
                if binds.is_empty() {
                    out.push_str(&body);
                } else {
                    let _ = write!(out, "(let ({}) {body})", binds.join(" "));
                }
            }
            MExpr::Ctor(d, k, args) => {
                let n = self.n;
                self.args(n.ctor(*d, *k), args, out);
            }
            MExpr::Let(_, v, body) => self.let_in(v, out, &mut |pr, out| pr.write(body, out)),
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
                self.match_chain(scrut, arms, out, &mut |pr, e, out| pr.write(e, out))
            }
            MExpr::Site(_, call) => self.write(call, out),
        }
    }

    fn binary(&mut self, head: &str, a: &MExpr, b: &MExpr, out: &mut String) {
        let _ = write!(out, "({head} ");
        self.write(a, out);
        out.push(' ');
        self.write(b, out);
        out.push(')');
    }
}

impl Encoded {
    /// A printer for the body of function `fun` (None = the property body), with its
    /// parameters (`|p0|…`, or the inputs `|x0|…`) in scope.
    pub fn printer(&self, fun: Option<FunId>) -> Printer<'_> {
        Printer::new(&self.names, self.options, self.param_names(fun))
    }

    /// The parameter names of function `fun`'s body (`|p0|…`), or of the property's (`|x0|…`).
    pub fn param_names(&self, fun: Option<FunId>) -> Vec<String> {
        match fun {
            Some(f) => param_names("p", self.fun_arity[f]),
            None => param_names("x", self.prop_arity),
        }
    }

    /// The SMT sort of `t`.
    pub fn sort(&self, t: &MTy) -> String {
        self.names.sort(t)
    }

    /// `t`'s validity predicate (A10), when it holds a Char.
    pub fn valid(&self, t: &MTy) -> Option<String> {
        self.names.valid(t)
    }

    /// Constructor `k` (in `MData::ctors` order) of instance `d`, quoted: applied to its
    /// fields as `(C f…)`, or alone when it has none.
    pub fn ctor(&self, d: DataId, k: usize) -> &str {
        self.names.ctor(d, k)
    }

    /// The value-sort data SCC holding instance `d` (sorted), if it is recursive: more than
    /// one member, or a field of `d`'s own instance (A19's induction candidates).
    pub fn recursive_scc(&self, d: DataId) -> Option<&[DataId]> {
        self.recursive_sccs[d].as_deref()
    }
}

fn param_names(prefix: &str, n: usize) -> Vec<String> {
    (0..n).map(|i| symbol(&format!("{prefix}{i}"))).collect()
}

/// `(|p0| S0) …` for `params`.
fn typed_params(prefix: &str, params: &[MTy], n: &Names) -> String {
    param_names(prefix, params.len())
        .into_iter()
        .zip(params)
        .map(|(x, t)| format!("({x} {})", n.sort(t)))
        .collect::<Vec<_>>()
        .join(" ")
}

/// Strongly connected components of the graph on `0..n` (only nodes where `keep` holds).
/// Tarjan's algorithm completes a component only after every component it reaches, so the
/// result is callee first: each component's successors are in it or earlier. Each component
/// is sorted. `edges[v]` are `v`'s successors. Recursive, but over at most the instance caps
/// (A4: 64 data, 256 functions).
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

/// One definition in a (possibly recursive) group: name, `(x S)…` text, result sort, body.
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

/// `(ite ((_ is C0) x) arm(0) (ite … arm(last)))` over instance `d`'s constructors; the last
/// constructor needs no test, since an instance's constructors are exhaustive.
fn ite_chain(n: &Names, d: DataId, x: &str, mut arm: impl FnMut(usize) -> String) -> String {
    let k = n.datas[d].ctors.len();
    debug_assert!(
        k > 0,
        "value sorts have constructors (mono refuses empty ones)"
    );
    let mut s = arm(k - 1);
    for i in (0..k - 1).rev() {
        s = format!("(ite {} {} {s})", n.tester(d, i, x), arm(i));
    }
    s
}

/// The encoder's state: the program, its names, and the text so far.
struct Enc<'a> {
    p: &'a Program,
    n: &'a Names,
    out: String,
    /// Each data instance's field references (`edges[d]`, sorted and deduplicated).
    data_edges: Vec<Vec<DataId>>,
    /// Value-sort data SCCs, callee first.
    data_sccs: Vec<Vec<DataId>>,
}

/// Each function's printed body, the functions each calls, and the entry's body, plus every
/// data instance some body compares.
struct Bodies {
    funs: Vec<String>,
    calls: Vec<Vec<FunId>>,
    /// Each axiom's `(assert …)` line (V6 A10).
    axioms: Vec<String>,
    prop: String,
    compares: BTreeSet<DataId>,
}

/// V6 A10: `(assert (forall ((|a{i}_{j}| S_j)…) (=> (and (valid …)…) BODY)))` for an axiom
/// with inputs `xs` of types `params` and printed body `body` (inline, never a helper's call,
/// so the solver's triggers see the real terms), annotated `(! … :pattern (T)…)` with
/// `triggers` when there are any; `(assert BODY)` without inputs.
fn axiom_text(n: &Names, xs: &[String], params: &[MTy], body: &str, triggers: &[String]) -> String {
    if xs.is_empty() {
        return format!("(assert {body})");
    }
    let bound: Vec<String> = xs
        .iter()
        .zip(params)
        .map(|(x, t)| format!("({x} {})", n.sort(t)))
        .collect();
    let guards: Vec<String> = xs
        .iter()
        .zip(params)
        .filter_map(|(x, t)| n.valid(t).map(|v| format!("({v} {x})")))
        .collect();
    let mut body = if guards.is_empty() {
        body.to_string()
    } else {
        format!("(=> {} {body})", and(&guards))
    };
    if !triggers.is_empty() {
        let pats: Vec<String> = triggers.iter().map(|t| format!(":pattern ({t})")).collect();
        body = format!("(! {body} {})", pats.join(" "));
    }
    format!("(assert (forall ({}) {body}))", bound.join(" "))
}

/// The trigger terms of an axiom (V6 A10): each application of an abstracted callee in `body`
/// whose arguments are built from the axiom's inputs (no let or match binder), literals,
/// constructors and calls of functions that stay applications (`kept`: opaque or recursive)
/// alone, and mention every input, printed over the inputs `xs`, deduplicated, in walk order.
/// A non-recursive `define-fun` is expanded by z3 (perhaps to an `ite`), which drops the
/// pattern, so a call of one is no trigger term. Without them z3 infers its own, and for an
/// equation over a recursive function (say
/// `(= (length (append a b)) (+ (length a) (length b)))`) it adds the multi-pattern
/// `{(length a), (length b)}`, which fires on every `length` term the search unfolds.
fn triggers(
    p: &Program,
    n: &Names,
    o: Options,
    kept: &[bool],
    xs: &[String],
    body: &MExpr,
) -> Vec<String> {
    fn walk(p: &Program, kept: &[bool], e: &MExpr, depth: u32, out: &mut Vec<MExpr>) {
        let kids: Vec<(&MExpr, u32)> = match e {
            MExpr::Int(_) | MExpr::Bool(_) | MExpr::Char(_) | MExpr::Unit | MExpr::Var(_) => {
                Vec::new()
            }
            MExpr::Call(f, args) => {
                if p.funs[*f].opaque
                    && let Some(args) = args
                        .iter()
                        .map(|a| shifted(kept, a, depth))
                        .collect::<Option<Vec<_>>>()
                {
                    out.push(MExpr::Call(*f, args));
                }
                args.iter().map(|a| (a, depth)).collect()
            }
            MExpr::Prim(_, args) | MExpr::Ctor(_, _, args) => {
                args.iter().map(|a| (a, depth)).collect()
            }
            MExpr::Div(_, _, a, b) | MExpr::Eq(_, a, b) | MExpr::Compare(_, a, b) => {
                vec![(a, depth), (b, depth)]
            }
            MExpr::Let(_, v, b) => vec![(v, depth), (b, depth + 1)],
            MExpr::If(c, t, f) => vec![(c, depth), (t, depth), (f, depth)],
            MExpr::Site(_, inner) | MExpr::IntToChar(_, inner) => vec![(&**inner, depth)],
            MExpr::Match(_, s, arms) => {
                let mut k = vec![(&**s, depth)];
                for (pat, rhs) in arms {
                    k.push((rhs, depth + binders(pat)));
                }
                k
            }
        };
        for (k, d) in kids {
            walk(p, kept, k, d, out);
        }
    }
    /// `e` (under `depth` binders of the axiom's body) over the inputs alone, or `None` when it
    /// mentions or introduces a binder.
    fn shifted(kept: &[bool], e: &MExpr, depth: u32) -> Option<MExpr> {
        let s = |x: &MExpr| shifted(kept, x, depth);
        let all = |xs: &[MExpr]| xs.iter().map(s).collect::<Option<Vec<_>>>();
        Some(match e {
            MExpr::Var(i) => MExpr::Var(i.checked_sub(depth)?),
            MExpr::Int(_) | MExpr::Bool(_) | MExpr::Char(_) | MExpr::Unit => e.clone(),
            MExpr::Call(f, a) if kept[*f] => MExpr::Call(*f, all(a)?),
            MExpr::Ctor(d, k, a) => MExpr::Ctor(*d, *k, all(a)?),
            // Interpreted operators (z3 refuses them in a pattern), expanded calls, binders.
            _ => return None,
        })
    }
    fn binders(pat: &MPat) -> u32 {
        match pat {
            MPat::Bind => 1,
            MPat::Ctor(_, _, subs) => subs.iter().map(binders).sum(),
            _ => 0,
        }
    }
    fn vars(e: &MExpr, seen: &mut BTreeSet<u32>) {
        match e {
            MExpr::Var(i) => {
                seen.insert(*i);
            }
            MExpr::Call(_, a) | MExpr::Ctor(_, _, a) => a.iter().for_each(|x| vars(x, seen)),
            _ => {}
        }
    }
    let mut found = Vec::new();
    walk(p, kept, body, 0, &mut found);
    let mut out: Vec<String> = Vec::new();
    for t in found {
        let mut seen = BTreeSet::new();
        vars(&t, &mut seen);
        if seen.len() != xs.len() {
            continue;
        }
        let text = Printer::new(n, o, xs.to_vec()).expr(&t);
        if !out.contains(&text) {
            out.push(text);
        }
    }
    out
}

fn print_bodies(p: &Program, n: &Names, o: Options) -> Bodies {
    let mut b = Bodies {
        funs: Vec::with_capacity(p.funs.len()),
        calls: Vec::with_capacity(p.funs.len()),
        axioms: Vec::with_capacity(p.axioms.len()),
        prop: String::new(),
        compares: BTreeSet::new(),
    };
    for fun in &p.funs {
        // An opaque function is declared, never defined (V6 A10).
        if fun.opaque {
            b.funs.push(String::new());
            b.calls.push(Vec::new());
            continue;
        }
        let mut pr = Printer::new(n, o, param_names("p", fun.params.len()));
        b.funs.push(pr.expr(&fun.body));
        b.compares.extend(pr.compares);
        b.calls.push(pr.calls.into_iter().collect());
    }
    // The functions that stay applications in the text: declared, or recursive.
    let mut kept: Vec<bool> = p.funs.iter().map(|f| f.opaque).collect();
    for c in sccs(p.funs.len(), &b.calls, &|_| true) {
        if recursive(&c, &b.calls) {
            c.iter().for_each(|&f| kept[f] = true);
        }
    }
    for (i, ax) in p.axioms.iter().enumerate() {
        let xs = param_names(&format!("a{i}_"), ax.params.len());
        let mut pr = Printer::new(n, o, xs.clone());
        let body = pr.expr(&ax.body);
        b.compares.extend(pr.compares);
        let ts = triggers(p, n, o, &kept, &xs, &ax.body);
        b.axioms.push(axiom_text(n, &xs, &ax.params, &body, &ts));
    }
    let mut pr = Printer::new(n, o, param_names("x", p.params.len()));
    b.prop = pr.expr(&p.body);
    b.compares.extend(pr.compares);
    b
}

impl Enc<'_> {
    /// `(declare-datatypes …)` per value-sort SCC.
    fn datatypes(&mut self) {
        let _ = writeln!(
            self.out,
            "(declare-datatypes (({UNIT_SORT} 0)) ((({UNIT}))))"
        );
        for c in &self.data_sccs {
            let heads: Vec<String> = c
                .iter()
                .map(|d| format!("({} 0)", self.n.datas[*d].sym))
                .collect();
            let bodies: Vec<String> = c
                .iter()
                .map(|&d| {
                    let ctors: Vec<String> = self.p.datas[d]
                        .ctors
                        .iter()
                        .zip(&self.n.datas[d].ctors)
                        .map(|(ct, syms)| {
                            let mut s = format!("({}", syms.sym);
                            for (sel, t) in syms.selectors.iter().zip(&ct.fields) {
                                let _ = write!(s, " ({sel} {})", self.n.sort(t));
                            }
                            s.push(')');
                            s
                        })
                        .collect();
                    format!("({})", ctors.join(" "))
                })
                .collect();
            let _ = writeln!(
                self.out,
                "(declare-datatypes ({}) ({}))",
                heads.join(" "),
                bodies.join(" ")
            );
        }
    }

    /// A10: `|valid:Char|`, always, and `valid:` per Char-holding SCC. Holding a Char is
    /// uniform across an SCC (its members reach each other), so the first member decides.
    fn validity(&mut self) {
        let _ = writeln!(
            self.out,
            "(define-fun {VALID_CHAR} ((|c| {BV21})) Bool (and (bvule |c| (_ bv1114111 21)) \
             (not (and (bvuge |c| (_ bv55296 21)) (bvule |c| (_ bv57343 21))))))"
        );
        let (p, n) = (self.p, self.n);
        for c in &self.data_sccs {
            let holds = n.datas[c[0]].valid.is_some();
            debug_assert!(c.iter().all(|d| n.datas[*d].valid.is_some() == holds));
            if !holds {
                continue;
            }
            let defs: Vec<Def> = c
                .iter()
                .map(|&d| {
                    let body = ite_chain(n, d, "|x|", |k| {
                        let parts: Vec<String> = p.datas[d].ctors[k]
                            .fields
                            .iter()
                            .enumerate()
                            .filter_map(|(f, ft)| {
                                n.valid(ft)
                                    .map(|v| format!("({v} {})", n.select(d, k, f, "|x|")))
                            })
                            .collect();
                        and(&parts)
                    });
                    Def {
                        name: n.datas[d].valid.clone().expect("holds a Char"),
                        params: format!("(|x| {})", n.datas[d].sym),
                        ret: "Bool".into(),
                        body,
                    }
                })
                .collect();
            emit_group(&mut self.out, &defs, recursive(c, &self.data_edges));
        }
    }

    /// A7: `tag:` and `compare:` for every instance in `compares` (closed under fields, so
    /// uniform across an SCC).
    fn compares(&mut self, compares: &BTreeSet<DataId>) {
        let (p, n) = (self.p, self.n);
        for c in &self.data_sccs {
            let needed = compares.contains(&c[0]);
            debug_assert!(c.iter().all(|d| compares.contains(d) == needed));
            if !needed {
                continue;
            }
            for &d in c {
                let chain = ite_chain(n, d, "|x|", |k| int_lit(p.datas[d].ctors[k].index as i64));
                let _ = writeln!(
                    self.out,
                    "(define-fun {} ((|x| {})) {BV63} {chain})",
                    n.datas[d].tag, n.datas[d].sym
                );
            }
            let defs: Vec<Def> = c
                .iter()
                .map(|&d| {
                    // Fields left to right: the first non-zero compare decides.
                    let same = ite_chain(n, d, "|a|", |k| {
                        let fields = &p.datas[d].ctors[k].fields;
                        let mut rest = String::new();
                        for (f, ft) in fields.iter().enumerate().rev() {
                            let cmp = compare_text(
                                n,
                                ft,
                                &n.select(d, k, f, "|a|"),
                                &n.select(d, k, f, "|b|"),
                            );
                            rest = if rest.is_empty() {
                                cmp
                            } else {
                                let ck = format!("|c{f}|");
                                format!("(let (({ck} {cmp})) (ite (= {ck} {ZERO}) {rest} {ck}))")
                            };
                        }
                        if rest.is_empty() { ZERO.into() } else { rest }
                    });
                    let tag = &n.datas[d].tag;
                    Def {
                        name: n.datas[d].compare.clone(),
                        params: format!("(|a| {0}) (|b| {0})", n.datas[d].sym),
                        ret: BV63.into(),
                        body: format!(
                            "(let ((|ta| ({tag} |a|)) (|tb| ({tag} |b|))) \
                             (ite (= |ta| |tb|) {same} (ite (bvslt |ta| |tb|) {M1} {ONE})))"
                        ),
                    }
                })
                .collect();
            emit_group(&mut self.out, &defs, recursive(c, &self.data_edges));
        }
    }

    /// Functions per call-graph SCC, callee first. `opaque` gets the same text, except that a
    /// recursive group's members are `declare-fun`s (see [`Encoded::opaque_decls`]).
    fn functions(&mut self, bodies: &mut [String], calls: &[Vec<FunId>], opaque: &mut String) {
        // Abstracted callees first (V6 A10): signatures only, in both texts.
        let start = self.out.len();
        for (f, fun) in self.p.funs.iter().enumerate().filter(|(_, f)| f.opaque) {
            let sorts: Vec<String> = fun.params.iter().map(|t| self.n.sort(t)).collect();
            let _ = writeln!(
                self.out,
                "(declare-fun {} ({}) {})",
                self.n.funs[f],
                sorts.join(" "),
                self.n.sort(&fun.ret)
            );
        }
        opaque.push_str(&self.out[start..]);
        let p = self.p;
        for c in sccs(p.funs.len(), calls, &|f| !p.funs[f].opaque) {
            let defs: Vec<Def> = c
                .iter()
                .map(|&f| {
                    let fun = &self.p.funs[f];
                    Def {
                        name: self.n.funs[f].clone(),
                        params: typed_params("p", &fun.params, self.n),
                        ret: self.n.sort(&fun.ret),
                        body: std::mem::take(&mut bodies[f]),
                    }
                })
                .collect();
            let rec = recursive(&c, calls);
            let start = self.out.len();
            emit_group(&mut self.out, &defs, rec);
            if rec {
                for (&f, d) in c.iter().zip(&defs) {
                    let sorts: Vec<String> = self.p.funs[f]
                        .params
                        .iter()
                        .map(|t| self.n.sort(t))
                        .collect();
                    let _ = writeln!(
                        opaque,
                        "(declare-fun {} ({}) {})",
                        d.name,
                        sorts.join(" "),
                        d.ret
                    );
                }
            } else {
                opaque.push_str(&self.out[start..]);
            }
        }
    }

    /// `(define-fun |prop| ((|x0| S0) …) RET body)`.
    fn entry(&mut self, entry: &str, body: &str) {
        let _ = writeln!(
            self.out,
            "(define-fun {entry} ({}) {} {body})",
            typed_params("x", &self.p.params, self.n),
            self.n.sort(&self.p.ret)
        );
    }
}

/// Each data instance's field references, sorted and deduplicated.
fn data_edges(p: &Program) -> Vec<Vec<DataId>> {
    p.datas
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
        .collect()
}

/// `compares` closed under field references: comparing a type compares its fields' types.
fn close(mut compares: BTreeSet<DataId>, edges: &[Vec<DataId>]) -> BTreeSet<DataId> {
    let mut work: Vec<DataId> = compares.iter().copied().collect();
    while let Some(d) = work.pop() {
        for &e in &edges[d] {
            if compares.insert(e) {
                work.push(e);
            }
        }
    }
    compares
}

/// `p` as SMT-LIB2 text (A7–A10). Recursive over expressions: run it on a thread with a
/// [`crate::STACK`]-sized stack.
pub fn encode(p: &Program, o: Options) -> Encoded {
    let n = Names::new(p);
    // Print every body first: that records the calls and compares each needs.
    let mut bodies = print_bodies(p, &n, o);
    let edges = data_edges(p);
    let mut enc = Enc {
        p,
        n: &n,
        out: String::new(),
        data_sccs: sccs(p.datas.len(), &edges, &|d| p.datas[d].sort),
        data_edges: edges,
    };
    let mut recursive_sccs = vec![None; p.datas.len()];
    for c in enc
        .data_sccs
        .iter()
        .filter(|c| recursive(c, &enc.data_edges))
    {
        for &d in c {
            recursive_sccs[d] = Some(c.clone());
        }
    }
    let compares = close(std::mem::take(&mut bodies.compares), &enc.data_edges);
    enc.datatypes();
    enc.validity();
    enc.compares(&compares);
    let mut opaque = enc.out.clone();
    enc.functions(&mut bodies.funs, &bodies.calls, &mut opaque);
    // V6 A10: the axioms, after every function, before the entry, in both texts.
    for a in &bodies.axioms {
        let _ = writeln!(enc.out, "{a}");
        let _ = writeln!(opaque, "{a}");
    }
    let entry = symbol("prop");
    let start = enc.out.len();
    enc.entry(&entry, &bodies.prop);
    opaque.push_str(&enc.out[start..]);
    let decls = enc.out;

    Encoded {
        decls,
        opaque_decls: opaque,
        entry,
        inputs: p.params.iter().map(|t| (n.sort(t), n.valid(t))).collect(),
        data_names: n
            .datas
            .iter()
            .map(|d| {
                (
                    d.raw.clone(),
                    d.ctors.iter().map(|c| c.raw.clone()).collect(),
                )
            })
            .collect(),
        sorts: n
            .datas
            .iter()
            .map(|d| (d.sym.clone(), d.valid.clone()))
            .collect(),
        recursive_sccs,
        fun_arity: p.funs.iter().map(|f| f.params.len()).collect(),
        prop_arity: p.params.len(),
        names: n,
        options: o,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clashing_names_get_numbered_suffixes() {
        let mut a = Alloc(HashSet::new());
        assert_eq!(a.fresh("T:A"), "T:A");
        assert_eq!(a.fresh("T:A"), "T:A~2");
        assert_eq!(a.fresh("T:A"), "T:A~3");
        // Clashes are decided after mangling.
        assert_eq!(a.fresh("a|b"), "a%7Cb");
        assert_eq!(a.fresh("a%7Cb"), "a%7Cb~2");
        assert_eq!(a.fresh("T:A~2"), "T:A~2~2");
    }

    #[test]
    fn sccs_are_callee_first() {
        // 0 → 1 ⇄ 2 → 3, 4 alone.
        let edges = vec![vec![1], vec![2], vec![1, 3], vec![], vec![]];
        assert_eq!(
            sccs(5, &edges, &|_| true),
            [vec![3], vec![1, 2], vec![0], vec![4]]
        );
        assert_eq!(sccs(5, &edges, &|v| v != 3), [vec![1, 2], vec![0], vec![4]]);
    }
}
