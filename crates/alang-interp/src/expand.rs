//! Expanding top-level splices (Plan 6 spec, "6b design"): `(def x (splice e))` runs `e` in the
//! interpreter, re-checks the code it generates against `x`'s type, and substitutes it for `x`'s
//! body. `eval` and `build` both prepare their programs here.

use std::collections::{HashMap, HashSet};

use alang_lower::{
    Collected, LowerError, LowerOptions, Member, Program, Source, collect, lower_collected,
    lower_extension,
};
use alang_store::{Codebase, EvalContext, HCore, HDef, HRecBind, Hash, TermRef};
use alang_syntax::{AstPath, DefDecl, Diagnostic, Lit, TopLevel};
use alang_types::{Labels, Scheme, check_program};

use crate::budget::{Budget, Config, Fault};
use crate::code::{Code, source, to_expr};
use crate::eval::fault_diagnostic;
use crate::heap::Obj;
use crate::locate::locate;
use crate::machine::{CapturedIo, Outcome, run};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Eval,
    Build,
}

impl Phase {
    fn code(self, what: &str) -> String {
        match self {
            Phase::Eval => format!("eval.{what}"),
            Phase::Build => format!("build.{what}"),
        }
    }
}

/// The hint of every `splice.io` refusal: what to do instead (C5 plan, B3).
const SPLICE_IO_HINT: &str = "a splice runs while the program is prepared and can't do io; to see what a splice generates, `view` its definition (`expanded`), eval its argument expression (Code prints as (quote …)), or step through it with debug_start";

type Key = (Hash, u32);

/// A cache of expanded splice definitions, keyed by member. An expansion depends only on the
/// member and the namespace it was expanded in, so a cache is sound for as long as the namespace
/// does not change; whoever owns one clears it after any change.
#[derive(Default)]
pub struct Expansions {
    /// Each expansion, with the generated code's source (for `expansion`).
    done: HashMap<Key, (HDef, String)>,
}

impl Expansions {
    pub fn clear(&mut self) {
        self.done.clear();
    }
}

/// Collects everything `entry` reaches, expands every top-level splice definition (running it in
/// the interpreter and re-checking the code it generates), and lowers the result. `Phase::Build`
/// forbids quotes that survive to runtime, uses `build.*` codes and clones polymorphic array
/// code per element class (`LowerOptions::specialize`, for native code only).
///
/// Every splice run, and printing the code it generates, draws from the one `budget`, so the
/// caller can run the program itself on what remains. Splices run under `config.for_splice()`:
/// seed 0, the virtual clock, and no io (`splice.io`), so nothing they do reaches `io`.
/// Expansions already in `cache` are reused (their splices are not run again), and new ones are
/// added to it.
#[allow(clippy::too_many_arguments)]
pub fn prepare(
    cb: &Codebase,
    cx: &EvalContext,
    entry: &HDef,
    phase: Phase,
    config: &Config,
    budget: &mut Budget,
    io: &mut CapturedIo,
    cache: &mut Expansions,
) -> Result<Program, Vec<Diagnostic>> {
    prepare_with_data(cb, cx, entry, &[], &[], phase, config, budget, io, cache)
}

/// `prepare`, with the data groups `extra` in the program's constructor table even when `entry`
/// never mentions them (a property's generated inputs may use constructors its code never names).
///
/// `extra` is not closed over field types, so the caller passes every data group the generated
/// values can contain. Constructor ids depend on the extras, so look them up in the same
/// `Program` you run.
///
/// Each member of `applied` (a data type's generate-via function, L1) is lowered too, with a
/// 1-ary function in `Program.applied` that an argument builder can call (`Inputs::apply`).
#[allow(clippy::too_many_arguments)]
pub fn prepare_with_data(
    cb: &Codebase,
    cx: &EvalContext,
    entry: &HDef,
    extra: &[Hash],
    applied: &[(Hash, u32)],
    phase: Phase,
    config: &Config,
    budget: &mut Budget,
    io: &mut CapturedIo,
    cache: &mut Expansions,
) -> Result<Program, Vec<Diagnostic>> {
    let mut ex = Expander {
        cb,
        src: cb,
        cx,
        phase,
        splice_config: config.for_splice(),
        budget,
        io,
        done: &mut cache.done,
        active: Vec::new(),
        skip: HashSet::new(),
    };
    let mut col = collect(cb, entry).map_err(|d| vec![d])?;
    for h in extra {
        col.add_data(cb, *h).map_err(|d| vec![d])?;
    }
    for m in applied {
        col.add_applied(cb, *m).map_err(|d| vec![d])?;
    }
    ex.resolve(&mut col, entry, true)?;
    let opts = LowerOptions {
        allow_quote: phase == Phase::Eval,
        // Element-class clones are for native code only (P4 spec §4.3): the interpreter runs
        // the generic functions.
        specialize: phase == Phase::Build,
    };
    let prog = lower_collected(&col, entry, opts).map_err(|e| vec![lower_diagnostic(phase, e)])?;
    prog.validate()
        .map_err(|m| vec![Diagnostic::new("internal", format!("invalid Low IR: {m}"))])?;
    Ok(prog)
}

/// `prepare` for `entry` as an extension of `base` (see `lower_extension`): `base`'s members
/// are neither expanded nor lowered again. Always `Phase::Eval`.
#[allow(clippy::too_many_arguments)]
pub fn prepare_extension(
    cb: &Codebase,
    cx: &EvalContext,
    base: &Program,
    entry: &HDef,
    config: &Config,
    budget: &mut Budget,
    io: &mut CapturedIo,
    cache: &mut Expansions,
) -> Result<Program, Vec<Diagnostic>> {
    prepare_extension_in(cb, cb, cx, base, entry, config, budget, io, cache)
}

/// `prepare_extension`, collecting groups through `src` (D2c B4: an overlay adding a debug
/// session's redefinitions, which are not in the store, to `cb`). Splices still run against
/// `cb`, but what they reach is collected through `src` too.
#[allow(clippy::too_many_arguments)]
pub fn prepare_extension_in(
    cb: &Codebase,
    src: &dyn Source,
    cx: &EvalContext,
    base: &Program,
    entry: &HDef,
    config: &Config,
    budget: &mut Budget,
    io: &mut CapturedIo,
    cache: &mut Expansions,
) -> Result<Program, Vec<Diagnostic>> {
    let phase = Phase::Eval;
    let mut ex = Expander {
        cb,
        src,
        cx,
        phase,
        splice_config: config.for_splice(),
        budget,
        io,
        done: &mut cache.done,
        active: Vec::new(),
        skip: base.members.keys().copied().collect(),
    };
    let mut col = collect(src, entry).map_err(|d| vec![d])?;
    // Before the first substitution, so base splices are not substituted only to be dropped.
    col.terms.retain(|k, _| !ex.skip.contains(k));
    ex.resolve(&mut col, entry, true)?;
    let prog = lower_extension(
        base,
        &col,
        entry,
        LowerOptions {
            allow_quote: true,
            specialize: false,
        },
    )
    .map_err(|e| vec![lower_diagnostic(phase, e)])?;
    prog.validate()
        .map_err(|m| vec![Diagnostic::new("internal", format!("invalid Low IR: {m}"))])?;
    Ok(prog)
}

/// The source of the code that the splice definition `key` generates: from `cache`, or by
/// expanding it now (as `Phase::Eval`, on a fresh budget from `config`), which adds it to `cache`.
pub fn expansion(
    cb: &Codebase,
    key: (Hash, u32),
    config: &Config,
    cache: &mut Expansions,
) -> Result<String, Vec<Diagnostic>> {
    if let Some((_, src)) = cache.done.get(&key) {
        return Ok(src.clone());
    }
    let cx = cb.eval_context().map_err(|d| vec![d])?;
    let one = |d| vec![d];
    let def = cb
        .term_group(&key.0)
        .map_err(one)?
        .into_iter()
        .nth(key.1 as usize)
        .ok_or_else(|| vec![Diagnostic::new("internal", "no such member")])?;
    if !is_splice(&def) {
        return Err(vec![Diagnostic::new("internal", "not a splice definition")]);
    }
    // `expand` reads only the member itself from `col`.
    let mut col = Collected::default();
    let name = cb.term_name(&key.0, key.1).map_err(one)?;
    col.terms.insert(key, Member { name, def });
    let mut ex = Expander {
        cb,
        src: cb,
        cx: &cx,
        phase: Phase::Eval,
        splice_config: config.for_splice(),
        budget: &mut Budget::new(config),
        io: &mut CapturedIo::with_limit(0),
        done: &mut cache.done,
        active: Vec::new(),
        skip: HashSet::new(),
    };
    ex.expand(&col, key)?;
    Ok(cache.done[&key].1.clone())
}

struct Expander<'a> {
    cb: &'a Codebase,
    /// Where groups are collected from: `cb`, or an overlay on it (`prepare_extension_in`).
    src: &'a dyn Source,
    cx: &'a EvalContext,
    phase: Phase,
    /// What splices run under: the caller's config `for_splice()`.
    splice_config: Config,
    /// Shared by every splice run.
    budget: &'a mut Budget,
    /// Where the splices' output would go: splices can't print, so it receives nothing.
    io: &'a mut CapturedIo,
    /// Expanded splice definitions (the caller's cache).
    done: &'a mut HashMap<Key, (HDef, String)>,
    /// The splice definitions being expanded, outermost first.
    active: Vec<Key>,
    /// Members of the program being extended (`prepare_extension`): already expanded and
    /// lowered there, so the top-level `resolve` drops them.
    skip: HashSet<Key>,
}

fn is_splice(d: &HDef) -> bool {
    matches!(d.body, HCore::Splice(_))
}

impl Expander<'_> {
    /// Expands the splice definitions in `col` that must be: when `all`, every one the program
    /// still reaches once the expanded ones are substituted (unreachable members are dropped,
    /// so code used only by splices is not lowered), otherwise those that `entry` reaches at stage 0 (it runs them). A
    /// splice definition reached only from quoted code is merely named by it; its body is
    /// replaced by a placeholder that is never run.
    fn resolve(
        &mut self,
        col: &mut Collected,
        entry: &HDef,
        all: bool,
    ) -> Result<(), Vec<Diagnostic>> {
        loop {
            self.substitute(col)?;
            if all {
                col.terms.retain(|k, _| !self.skip.contains(k));
                prune(col, entry);
            }
            let next = if all {
                col.terms
                    .iter()
                    .find(|(_, m)| is_splice(&m.def))
                    .map(|(k, _)| *k)
            } else {
                stage0_splice(col, entry)
            };
            let Some(key) = next else { break };
            self.expand(col, key)?;
        }
        if !all {
            for m in col.terms.values_mut() {
                if is_splice(&m.def) {
                    m.def.body = HCore::Lit(Lit::Unit);
                }
            }
        }
        Ok(())
    }

    /// Puts every already expanded definition into `col`, along with what it reaches.
    fn substitute(&self, col: &mut Collected) -> Result<(), Vec<Diagnostic>> {
        loop {
            let pending: Vec<Key> = col
                .terms
                .iter()
                .filter(|(k, m)| is_splice(&m.def) && self.done.contains_key(k))
                .map(|(k, _)| *k)
                .collect();
            if pending.is_empty() {
                return Ok(());
            }
            for k in pending {
                let def = self.done[&k].0.clone();
                let more = collect(self.src, &def).map_err(|d| vec![d])?;
                col.terms.get_mut(&k).expect("pending is in col").def = def;
                col.expanded.insert(k);
                absorb(col, more);
            }
        }
    }

    /// Expands the splice definition at `key` (a member of `col`) and records it in `done`.
    fn expand(&mut self, col: &Collected, key: Key) -> Result<(), Vec<Diagnostic>> {
        let m = &col.terms[&key];
        let name = m.name.clone();
        if let Some(pos) = self.active.iter().position(|k| *k == key) {
            let chain: Vec<String> = self.active[pos..]
                .iter()
                .map(|k| self.name(col, *k))
                .collect();
            let mut msg = format!("expanding `{}` needs ", chain[0]);
            for n in &chain[1..] {
                msg.push_str(&format!("`{n}`, which needs "));
            }
            msg.push_str(&format!("`{}` itself", chain[0]));
            return Err(vec![
                Diagnostic::new(self.phase.code("splice_cycle"), msg).at_path(&AstPath::root(name)),
            ]);
        }
        // V3 records a splice definition's effects as its splice expression's, plus `exn div`.
        if m.def.effects.iter().any(|l| l == "io") {
            return Err(vec![
                Diagnostic::new(
                    "splice.io",
                    format!(
                        "expanding `{name}` would perform io: its splice's effects are [{}]",
                        m.def.effects.join(" ")
                    ),
                )
                .at_path(&AstPath::root(name))
                .hint(SPLICE_IO_HINT),
            ]);
        }
        let HCore::Splice(e) = &m.def.body else {
            unreachable!("only splice definitions are expanded")
        };
        let scheme = self.cx.scheme_of(&m.def, key.0);
        let entry = HDef {
            scheme: m.def.scheme.clone(),
            tyvars: m.def.tyvars.clone(),
            effects: m.def.effects.clone(),
            body: globalize(e, key.0),
        };
        self.active.push(key);
        let r = self.run_splice(&name, &entry);
        self.active.pop();
        let (term, prog) = r?;
        let Some(scheme) = scheme else {
            return Err(vec![
                Diagnostic::new(
                    self.phase.code("splice_ill_typed"),
                    format!(
                        "this version of `{name}` cannot be re-checked: its type mentions a data \
                         type that is no longer in the namespace"
                    ),
                )
                .at_path(&AstPath::root(name)),
            ]);
        };
        let done = recheck(
            self.cx,
            self.phase,
            &name,
            &scheme,
            &term,
            &prog,
            self.budget,
        )
        .map_err(|d| vec![d])?;
        self.done.insert(key, done);
        Ok(())
    }

    fn name(&self, col: &Collected, k: Key) -> String {
        col.terms
            .get(&k)
            .map(|m| m.name.clone())
            .unwrap_or_else(|| k.0.short())
    }

    /// Runs a splice expression; its value is the generated code.
    fn run_splice(&mut self, name: &str, entry: &HDef) -> Result<(Code, Program), Vec<Diagnostic>> {
        let blame = |d: Diagnostic| vec![d.at_path(&AstPath::root(name))];
        let mut col = collect(self.src, entry).map_err(|d| vec![d])?;
        self.resolve(&mut col, entry, false)?;
        let prog = lower_collected(
            &col,
            entry,
            LowerOptions {
                allow_quote: true,
                specialize: false,
            },
        )
        .map_err(|e| blame(lower_diagnostic(self.phase, e)))?;
        prog.validate()
            .map_err(|m| vec![Diagnostic::new("internal", format!("invalid Low IR: {m}"))])?;
        let io = &mut *self.io;
        let (r, mut heap) = run(&prog, io, &self.splice_config, self.budget);
        let w = match r {
            Ok(Outcome::Value(w)) => w,
            Ok(Outcome::Exited(n)) => {
                return Err(vec![Diagnostic::new(
                    "internal",
                    format!("the splice of `{name}` exited with {n} although exit is io"),
                )]);
            }
            Err(f) => {
                let d = fault_diagnostic(&f, &io.stdout, locate(self.cb, None, &f));
                // The backstop (`Guard::Splice`): io the static check could not see.
                let d = match (f.code, d.hint.clone()) {
                    ("splice.io", Some(h)) => d.hint(format!("{SPLICE_IO_HINT}\n\n{h}")),
                    ("splice.io", None) => d.hint(SPLICE_IO_HINT),
                    _ => d,
                };
                return Err(blame(d));
            }
        };
        let term = match heap.get(w) {
            Some(Obj::Code(t)) => (**t).clone(),
            _ => {
                return Err(vec![Diagnostic::new(
                    "internal",
                    format!("the splice of `{name}` did not produce code"),
                )]);
            }
        };
        heap.dec(w)
            .map_err(|f| blame(fault_diagnostic(&f, &io.stdout, locate(self.cb, None, &f))))?;
        if self.splice_config.check_leaks && heap.live() != 0 {
            return Err(vec![
                Diagnostic::new(
                    "internal",
                    format!(
                        "{} objects are still alive after running the splice of `{name}`",
                        heap.live()
                    ),
                )
                .hint("a reference-counting bug, or a cycle through a Ref or Array"),
            ]);
        }
        Ok((term, prog))
    }
}

/// The first unexpanded splice definition that `entry` reaches at stage 0 (outside quotes, or in
/// a splice inside one), through the stage-0 code of the definitions it reaches.
fn stage0_splice(col: &Collected, entry: &HDef) -> Option<Key> {
    let mut seen: HashSet<Key> = HashSet::new();
    let mut todo: Vec<Key> = Vec::new();
    stage0_refs(&entry.body, None, 0, &mut todo);
    while let Some(k) = todo.pop() {
        if !seen.insert(k) {
            continue;
        }
        let Some(m) = col.terms.get(&k) else { continue };
        if is_splice(&m.def) {
            return Some(k);
        }
        stage0_refs(&m.def.body, Some(k.0), 0, &mut todo);
    }
    None
}

/// The definitions `e` refers to at stage 0. `level` is the current quote depth.
fn stage0_refs(e: &HCore, group: Option<Hash>, level: u32, out: &mut Vec<Key>) {
    let go = |e: &HCore, out: &mut Vec<Key>| stage0_refs(e, group, level, out);
    match e {
        HCore::Ref { target, .. } => {
            if level == 0 {
                match target {
                    TermRef::Def { group, index } => out.push((*group, *index)),
                    TermRef::Local(i) => {
                        if let Some(g) = group {
                            out.push((g, *i));
                        }
                    }
                }
            }
        }
        HCore::Ctor { args, .. } => args.iter().for_each(|a| go(a, out)),
        HCore::App(f, a) => {
            go(f, out);
            go(a, out);
        }
        HCore::Lam { body, .. } => go(body, out),
        HCore::Let { value, body, .. } => {
            go(value, out);
            go(body, out);
        }
        HCore::LetRec { binds, body } => {
            binds.iter().for_each(|b| go(&b.value, out));
            go(body, out);
        }
        HCore::If(a, b, c) => {
            go(a, out);
            go(b, out);
            go(c, out);
        }
        HCore::Match { scrut, arms, .. } => {
            go(scrut, out);
            for (_, b) in arms {
                go(b, out);
            }
        }
        HCore::Quote(b) => stage0_refs(b, group, level + 1, out),
        HCore::Splice(b) => stage0_refs(b, group, level.saturating_sub(1), out),
        HCore::Lit(_) | HCore::Var { .. } | HCore::Builtin { .. } => {}
        HCore::Op { .. } | HCore::Hole { .. } => {}
        HCore::Handle {
            body, clauses, ret, ..
        } => [&**body]
            .into_iter()
            .chain(clauses)
            .chain(ret.as_deref())
            .for_each(|c| go(c, out)),
    }
}

/// Drops the members of `col` that `entry` no longer reaches (at any stage: quoted code names
/// definitions too). Expanding a splice replaces its body, so what only the splice expression
/// used, such as a code generator, is left behind. The canonical-via functions of the
/// collected types and the applied members are roots too.
fn prune(col: &mut Collected, entry: &HDef) {
    let mut seen: HashSet<Key> = HashSet::new();
    let mut todo: Vec<Key> = col.canonical.values().map(|c| c.fun).collect();
    todo.extend(col.applied.iter().copied());
    refs(&entry.body, None, &mut todo);
    while let Some(k) = todo.pop() {
        if !seen.insert(k) {
            continue;
        }
        if let Some(m) = col.terms.get(&k) {
            refs(&m.def.body, Some(k.0), &mut todo);
        }
    }
    col.terms.retain(|k, _| seen.contains(k));
}

/// The definitions `e` refers to, at any stage.
fn refs(e: &HCore, group: Option<Hash>, out: &mut Vec<Key>) {
    let go = |e: &HCore, out: &mut Vec<Key>| refs(e, group, out);
    match e {
        HCore::Ref { target, .. } => match target {
            TermRef::Def { group, index } => out.push((*group, *index)),
            TermRef::Local(i) => {
                if let Some(g) = group {
                    out.push((g, *i));
                }
            }
        },
        HCore::Ctor { args, .. } => args.iter().for_each(|a| go(a, out)),
        HCore::App(f, a) => {
            go(f, out);
            go(a, out);
        }
        HCore::Lam { body, .. } => go(body, out),
        HCore::Let { value, body, .. } => {
            go(value, out);
            go(body, out);
        }
        HCore::LetRec { binds, body } => {
            binds.iter().for_each(|b| go(&b.value, out));
            go(body, out);
        }
        HCore::If(a, b, c) => {
            go(a, out);
            go(b, out);
            go(c, out);
        }
        HCore::Match { scrut, arms, .. } => {
            go(scrut, out);
            for (_, b) in arms {
                go(b, out);
            }
        }
        HCore::Quote(b) | HCore::Splice(b) => go(b, out),
        HCore::Lit(_) | HCore::Var { .. } | HCore::Builtin { .. } => {}
        HCore::Op { .. } | HCore::Hole { .. } => {}
        HCore::Handle {
            body, clauses, ret, ..
        } => [&**body]
            .into_iter()
            .chain(clauses)
            .chain(ret.as_deref())
            .for_each(|c| go(c, out)),
    }
}

/// `e` (from group `group`) with its group-local references made global: the splice expression
/// runs as a standalone entry, outside any group.
fn globalize(e: &HCore, group: Hash) -> HCore {
    let go = |e: &HCore| globalize(e, group);
    match e {
        HCore::Ref {
            target: TermRef::Local(i),
            inst,
        } => HCore::Ref {
            target: TermRef::Def { group, index: *i },
            inst: inst.clone(),
        },
        HCore::Ref { .. } | HCore::Lit(_) | HCore::Var { .. } | HCore::Builtin { .. } => e.clone(),
        HCore::Ctor {
            ty,
            index,
            inst,
            args,
        } => HCore::Ctor {
            ty: ty.clone(),
            index: *index,
            inst: inst.clone(),
            args: args.iter().map(go).collect(),
        },
        HCore::App(f, a) => HCore::App(Box::new(go(f)), Box::new(go(a))),
        HCore::Lam { param_ty, body } => HCore::Lam {
            param_ty: param_ty.clone(),
            body: Box::new(go(body)),
        },
        HCore::Let {
            tparams,
            value,
            body,
        } => HCore::Let {
            tparams: tparams.clone(),
            value: Box::new(go(value)),
            body: Box::new(go(body)),
        },
        HCore::LetRec { binds, body } => HCore::LetRec {
            binds: binds
                .iter()
                .map(|b| HRecBind {
                    tparams: b.tparams.clone(),
                    ty: b.ty.clone(),
                    value: go(&b.value),
                })
                .collect(),
            body: Box::new(go(body)),
        },
        HCore::If(a, b, c) => HCore::If(Box::new(go(a)), Box::new(go(b)), Box::new(go(c))),
        HCore::Match {
            scrut,
            scrut_ty,
            arms,
        } => HCore::Match {
            scrut: Box::new(go(scrut)),
            scrut_ty: scrut_ty.clone(),
            arms: arms.iter().map(|(p, b)| (p.clone(), go(b))).collect(),
        },
        HCore::Quote(b) => HCore::Quote(Box::new(go(b))),
        HCore::Splice(b) => HCore::Splice(Box::new(go(b))),
        HCore::Op { .. } | HCore::Hole { .. } => e.clone(),
        HCore::Handle {
            effect,
            inst,
            body,
            clauses,
            ret,
        } => HCore::Handle {
            effect: *effect,
            inst: inst.clone(),
            body: Box::new(go(body)),
            clauses: clauses.iter().map(go).collect(),
            ret: ret.as_deref().map(|r| Box::new(go(r))),
        },
    }
}

/// Merges `from` into `into`, keeping existing entries (which may already be expanded).
fn absorb(into: &mut Collected, from: Collected) {
    for (k, m) in from.terms {
        into.terms.entry(k).or_insert(m);
    }
    for (k, d) in from.data {
        into.data.entry(k).or_insert(d);
    }
    for (k, n) in from.data_names {
        into.data_names.entry(k).or_insert(n);
    }
    for (k, e) in from.effects {
        into.effects.entry(k).or_insert(e);
    }
    for (k, c) in from.canonical {
        into.canonical.entry(k).or_insert(c);
    }
    into.applied.extend(from.applied);
}

/// Checks generated code as a fresh definition `{name}%splice` with type `scheme` (the spliced
/// member's own, which may be an old version's), and converts it. References to `name` itself
/// resolve to its member, which lowering maps to the expansion. Printing the code draws from
/// `budget`.
fn recheck(
    cx: &EvalContext,
    phase: Phase,
    name: &str,
    scheme: &Scheme,
    term: &Code,
    prog: &Program,
    budget: &mut Budget,
) -> Result<(HDef, String), Diagnostic> {
    let blame = |f: Fault| fault_diagnostic(&f, "", (None, None)).at_path(&AstPath::root(name));
    let decl = DefDecl {
        name: format!("{name}%splice"),
        // Exact: every row is checked, so the generated code can't widen the definition's.
        ann: Some(scheme.to_surface_exact()),
        body: to_expr(term, prog, budget).map_err(blame)?,
    };
    let generated = decl.body.to_sexpr().to_string();
    let checked = match check_program(cx.env(), &[TopLevel::Def(decl)]) {
        Ok(c) => c,
        Err(ds) => {
            let message = ds
                .first()
                .map(|d| d.message.clone())
                .unwrap_or_else(|| "the generated code does not type-check".into());
            let src = source(term, prog, budget).map_err(blame)?;
            return Err(Diagnostic::new(phase.code("splice_ill_typed"), message)
                .at_path(&AstPath::root(name))
                .hint(format!("generated code: {src}")));
        }
    };
    // Evaluating the generated code happens where the definition is first used, whose effects
    // were checked as the splice's: running generated code may only fault or diverge (A7).
    let effects = checked.defs[0].effects;
    if !Labels::EXN.union(Labels::DIV).contains(effects) {
        let src = source(term, prog, budget).map_err(blame)?;
        return Err(Diagnostic::new(
            phase.code("splice_ill_typed"),
            format!(
                "the generated code has effects {effects} when it is evaluated; a spliced \
                 definition may only have [exn div]"
            ),
        )
        .at_path(&AstPath::root(name))
        .hint(format!("generated code: {src}")));
    }
    Ok((cx.convert(&checked.defs[0])?, generated))
}

fn lower_diagnostic(phase: Phase, e: LowerError) -> Diagnostic {
    match e {
        LowerError::Unsupported { what, def } => Diagnostic::new(
            phase.code("unsupported"),
            format!("`{what}` cannot be lowered (in `{def}`)"),
        )
        .at_path(&AstPath::root(def)),
        LowerError::QuoteAtRuntime { def } => Diagnostic::new(
            phase.code("quote_at_runtime"),
            format!("`{def}` builds quoted code at runtime; quotes may only run inside a splice"),
        )
        .at_path(&AstPath::root(def)),
        LowerError::Source(d) => d,
        LowerError::Internal(m) => Diagnostic::new("internal", m),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::code::CodeTerm;
    use alang_lower::lower;
    use alang_types::check_expr;

    #[test]
    fn ill_typed_generated_code_is_reported_with_its_source() {
        let mut cb = Codebase::open_in_memory().unwrap();
        cb.define("(def x : Int 1)").unwrap();
        let cx = cb.eval_context().unwrap();
        let checked = check_expr(cx.env(), &alang_syntax::parse_expr("x").unwrap()).unwrap();
        let prog = lower(&cb, &cx.convert(&checked).unwrap()).unwrap();
        let term = Code::new(CodeTerm::Lit(Lit::Str("no".into()))).unwrap();
        let scheme = cx.env().globals["x"].clone();
        let mut budget = Budget::new(&Config::default());
        let d = recheck(&cx, Phase::Eval, "x", &scheme, &term, &prog, &mut budget).unwrap_err();
        assert_eq!(d.code, "eval.splice_ill_typed");
        assert_eq!(d.path.as_deref(), Some("x"));
        assert!(
            d.hint
                .as_deref()
                .unwrap()
                .contains("generated code: \"no\""),
            "{d:?}"
        );
    }
}
