//! `debug_eval` on the session thread (A14, A15): a probe's function, lowered as an extension
//! of the session's program, applied to a paused frame's binders in the paused heap.

use alang_lower::{Fun, Program};
use alang_store::{Binder, NO_NODE, SourceMap};
use alang_syntax::Diagnostic;
use alang_types::{Opacity, SHAPE_NODES, Shape};

use super::hook::{DebugHook, Point, show_budget};
use super::inspect::{cache_liveness, locals, owned, remake, task_frames, visible};
use super::shape::shape;
use super::{DebugError, FrameSite, LocalShapes, SetValue};
use crate::budget::{Budget, Config, Fault, Site};
use crate::control::Halt;
use crate::heap::Heap;
use crate::locate::trace_lines;
use crate::machine::Inputs;
use crate::machine::{CapturedIo, Frame, GState, Guard, Machine, NoHook, Outcome, Shown};
use crate::structural::show_raw;
use crate::tasks::TaskId;
use crate::value::Word;

/// The most bytes of an evaluated value shown.
const VALUE_BYTES: usize = 10_000;

/// What `Cmd::Eval` asks for (boxed: a `Program` is large).
pub(crate) struct EvalRequest {
    /// The frame, as `site` described it when the expression was typed.
    pub(crate) site: FrameSite,
    pub(crate) ext: Program,
    pub(crate) scope: Vec<(Binder, String, bool)>,
    /// Stops the sub-run (the request's cancellation).
    pub(crate) halt: Halt,
}

/// `debug.set_local`'s message for `name`, which is not one of the frame's locals `names`.
pub(super) fn no_local(name: &str, names: &[&str]) -> String {
    if names.is_empty() {
        format!("no local `{name}`: this frame has no locals")
    } else {
        format!(
            "no local `{name}` in this frame; locals: {}",
            names.join(", ")
        )
    }
}

/// Task `task` (default: the paused one) and the depth of its frame `frame` from the innermost,
/// when it has one.
fn frame_of(m: &Machine, task: Option<u32>, frame: usize) -> Result<(TaskId, usize), DebugError> {
    let t = task.unwrap_or(m.cur);
    if t as usize >= m.tasks.len() {
        return Err(DebugError::BadFrame(format!("there is no task {t}")));
    }
    let n = task_frames(m, t).len();
    if frame >= n {
        return Err(DebugError::BadFrame(format!(
            "task {t} has {n} frames; frame {frame} is not one of them"
        )));
    }
    Ok((t, frame))
}

/// Frame `i` (from the innermost) of task `t`.
fn frame_ref<'m>(m: &'m Machine, t: TaskId, i: usize) -> &'m Frame {
    let fs = task_frames(m, t);
    &fs[fs.len() - 1 - i]
}

impl DebugHook {
    /// Frame `i` of task `t`'s function, point and map; a frame without a map has no source to
    /// evaluate in.
    fn located<'a>(
        &'a self,
        m: &'a Machine,
        t: TaskId,
        i: usize,
    ) -> Result<(&'a Fun, Point, &'a SourceMap), DebugError> {
        let fr = frame_ref(m, t, i);
        let p = self.frame_point(m, t, i, fr);
        let fun = &m.prog.funs[fr.fun as usize];
        let map = self
            .maps
            .of(fun)
            .filter(|map| p.node != NO_NODE && (p.node as usize) < map.len())
            .ok_or_else(|| {
                DebugError::BadFrame(format!(
                    "frame {i} of task {t} (in {}) has no source location to evaluate in",
                    self.maps.fun_name(fun)
                ))
            })?;
        Ok((fun, p, map))
    }

    /// Where frame `frame` of `task` is, for typing an expression there.
    pub(super) fn site(
        &self,
        m: &Machine,
        task: Option<u32>,
        frame: usize,
    ) -> Result<FrameSite, DebugError> {
        let (t, i) = frame_of(m, task, frame)?;
        let (fun, p, _) = self.located(m, t, i)?;
        Ok(FrameSite {
            task: t,
            frame: i,
            serial: frame_ref(m, t, i).serial,
            member: fun.origin,
            node: p.node,
        })
    }

    /// The visible locals of the frame at `site`, outermost first, with what their values show
    /// of their types (D1.5). A local the frame no longer holds is `Opaque(Unknown)`.
    pub(super) fn shapes(
        &self,
        m: &mut Machine,
        site: FrameSite,
    ) -> Result<LocalShapes, DebugError> {
        let (t, i) = (site.task, site.frame);
        if self.site(m, Some(t), i).ok() != Some(site) {
            return Err(DebugError::BadFrame(format!(
                "frame {i} of task {t} changed since its site was read"
            )));
        }
        cache_liveness(m, &[(t, i)]);
        let m: &Machine = m;
        let (fun, p, map) = self.located(m, t, i)?;
        let fr = frame_ref(m, t, i);
        let scope = map.scope(map.outermost(p.node));
        let held = visible(&scope, locals(fun, &scope, fr, &owned(m, fr, p)));
        Ok(held
            .into_iter()
            .map(|l| {
                let shape = match l.word {
                    // Each local has its own budget.
                    Some(w) => {
                        let mut left = SHAPE_NODES;
                        shape(&m.heap, m.prog, w, &mut left)
                    }
                    None => Shape::Opaque(Opacity::Unknown),
                };
                (l.name, shape)
            })
            .collect())
    }

    /// Why `ext` cannot be an extension of the session's program, if it cannot: it must keep
    /// every function, global and constructor (checked by count and by the functions' names).
    fn not_an_extension(&self, m: &Machine, ext: &Program) -> Option<String> {
        let base = m.prog;
        if ext.funs.len() < base.funs.len()
            || ext.globals.len() < base.globals.len()
            || ext.ctors.len() < base.ctors.len()
        {
            return Some("it has fewer functions, globals or constructors".into());
        }
        let same = base
            .funs
            .iter()
            .zip(&ext.funs)
            .all(|(a, b)| a.name == b.name && a.def == b.def && a.origin == b.origin)
            && base
                .globals
                .iter()
                .zip(&ext.globals)
                .all(|(a, b)| a.name == b.name && a.init == b.init);
        (!same).then(|| "its functions or globals are not the session's".into())
    }

    /// `f`, a fault of an eval's sub-run, as a diagnostic: its innermost located site's path,
    /// and its backtrace in the hint.
    fn eval_fault(&self, f: Fault) -> DebugError {
        if f.code == "debug.eval_effect" {
            return DebugError::Effect(f.message);
        }
        // Members only the expression reaches have no map in the session: the innermost is
        // named by the fault itself.
        let line = |site: &Site| match self.maps.with_node(site.member, site.node) {
            Some(map) => map.location(site.node),
            None if site.member.is_some() && site.member == f.origin && !f.def.is_empty() => {
                format!("in {}", f.def)
            }
            None => format!("in {}", self.maps.name(site.member)),
        };
        let lines = trace_lines(&f, |_, site| format!("  {}", line(site)));
        let mut d = Diagnostic::new(f.code, f.message.clone());
        if let Some(site) = f.trace.first()
            && let Some(map) = self.maps.with_node(site.member, site.node)
        {
            d.path = Some(map.path(site.node).to_string());
        }
        if !lines.is_empty() {
            d.hint = Some(format!("backtrace:\n{}", lines.join("\n")));
        }
        DebugError::Diagnostics(vec![d])
    }

    /// `debug_eval`'s request: `run_probe`.
    pub(super) fn eval(&self, m: &mut Machine, r: EvalRequest) -> Result<String, DebugError> {
        self.run_probe(m, r.site, &r.ext, &r.scope, r.halt)
    }

    /// `Session::set_locals` (D2b B10): sets the paused frame's locals at once. Every name is
    /// checked first; then every probe of `sets` runs in the paused frame at `site` (`halt`
    /// stops them), each seeing the frame as it was; only when all have given a value is each
    /// stored in its local's variable, releasing the value it held. A refusal or a failed probe
    /// sets nothing (the values already given are released). Returns the new values, printed,
    /// in `sets`' order.
    pub(super) fn set_all(
        &self,
        m: &mut Machine,
        site: FrameSite,
        sets: &[(String, SetValue)],
        halt: Halt,
    ) -> Result<Vec<String>, DebugError> {
        let refuse = |message: String| {
            DebugError::Diagnostics(vec![Diagnostic::new("debug.set_local", message)])
        };
        if site.task != m.cur || site.frame != 0 {
            return Err(refuse(
                "only the paused frame's locals can be set (frame 0 of the paused task)".into(),
            ));
        }
        if self.site(m, Some(site.task), 0).ok() != Some(site) {
            return Err(DebugError::BadFrame(format!(
                "frame 0 of task {} changed since its site was read",
                site.task
            )));
        }
        cache_liveness(m, &[(site.task, 0)]);
        let mut vars = Vec::with_capacity(sets.len());
        {
            let m: &Machine = m;
            let (fun, p, map) = self.located(m, site.task, 0)?;
            let fr = frame_ref(m, site.task, 0);
            let scope = map.scope(map.outermost(p.node));
            let owned = owned(m, fr, p);
            let held = visible(&scope, locals(fun, &scope, fr, &owned));
            for (name, _) in sets {
                let Some(l) = held.iter().find(|l| &l.name == name) else {
                    let names: Vec<&str> = held.iter().map(|l| l.name.as_str()).collect();
                    return Err(refuse(no_local(name, &names)));
                };
                if l.code.is_some() {
                    return Err(refuse(format!(
                        "`{name}` is a `letrec` member: it has no variable of its own to set"
                    )));
                }
                let &(var, _) = fun
                    .binders
                    .iter()
                    .find(|(_, b)| *b == l.binder)
                    .expect("a local that is not a member has a binder");
                if !owned.contains(&var) {
                    return Err(refuse(format!(
                        "the frame no longer holds `{name}` here (it was moved, or is not used \
                         after this point), so setting it changes nothing"
                    )));
                }
                if vars.contains(&var) {
                    return Err(refuse(format!("`{name}` is set twice")));
                }
                vars.push(var);
            }
        }
        // Every probe first, each on the frame as it was.
        let mut words = Vec::with_capacity(sets.len());
        for (_, v) in sets {
            match self.run_probe_word(m, site, &v.ext, &v.scope, halt.clone()) {
                Ok(w) => words.push(w),
                Err(e) => {
                    for w in words {
                        let _ = m.heap.dec(w);
                    }
                    return Err(e);
                }
            }
        }
        // The paused task's frames are the machine's (`task_frames`).
        let mut olds = Vec::with_capacity(sets.len());
        let fr = m.frames.last_mut().expect("a paused frame");
        for (&var, &w) in vars.iter().zip(&words) {
            olds.push(std::mem::replace(&mut fr.locals[var as usize], w));
        }
        // The frame owned the old values (checked above). The locals are set already: a failure
        // here is the heap's, not the overrides'.
        for old in olds {
            m.heap.dec(old).map_err(|f| {
                DebugError::Diagnostics(vec![Diagnostic::new(
                    "internal",
                    format!(
                        "the locals were set, but releasing an old value failed: {}",
                        f.message
                    ),
                )])
            })?;
        }
        Ok(words
            .into_iter()
            .map(|w| {
                show_raw(&m.heap, m.prog, w, VALUE_BYTES, &mut show_budget())
                    .unwrap_or_else(|_| "…".into())
            })
            .collect())
    }

    /// Runs `ext`'s entry (a probe's function) applied to the binders `scope` of the frame at
    /// `site`, on a sub-machine that borrows the paused heap (A14) and refuses effects (A15),
    /// with the session's limits afresh; `halt` stops it. Returns the value, printed. The
    /// session's machine is left as it was: a sub-run that ends or unwinds gives back every
    /// reference it took. One cut short by a fault that ends a run (its step budget, the heap
    /// limit) leaves its frames' references held, so their objects stay allocated until the
    /// session ends; nothing is freed early. `debug_eval` and breakpoint conditions (B4).
    pub(super) fn run_probe(
        &self,
        m: &mut Machine,
        site: FrameSite,
        ext: &Program,
        scope: &[(Binder, String, bool)],
        halt: Halt,
    ) -> Result<String, DebugError> {
        let keep = |_: &mut Heap, _: String| {};
        self.sub_run(m, site, ext, scope, halt, keep, |sub, args| {
            // Shown in the sub-run, before its globals are released (L1 A7).
            match sub.run_shown_with(&mut NoHook, args, Some(VALUE_BYTES))? {
                Shown::Value(s) => Ok(s),
                Shown::Exited(_) => Err(Fault::internal("a pure expression exited the program")),
            }
        })
    }

    /// `run_probe`, returning the value itself, not printed: the caller holds one reference to
    /// it (watch targets, B6).
    pub(super) fn run_probe_word(
        &self,
        m: &mut Machine,
        site: FrameSite,
        ext: &Program,
        scope: &[(Binder, String, bool)],
        halt: Halt,
    ) -> Result<Word, DebugError> {
        // A value the sub-run gave but whose globals failed to release is not handed out.
        let discard = |h: &mut Heap, w: Word| {
            let _ = h.dec(w);
        };
        self.sub_run(m, site, ext, scope, halt, discard, |sub, args| {
            match sub.run_with(&mut NoHook, args)? {
                Outcome::Value(w) => Ok(w),
                Outcome::Exited(_) => Err(Fault::internal("a pure expression exited the program")),
            }
        })
    }

    /// `run_probe`'s sub-run, `run` running the sub-machine on the arguments it is given.
    /// `discard` releases what `run` gave when the sub-run then fails to release its globals.
    #[allow(clippy::too_many_arguments)]
    fn sub_run<T>(
        &self,
        m: &mut Machine,
        site: FrameSite,
        ext: &Program,
        scope: &[(Binder, String, bool)],
        halt: Halt,
        discard: impl FnOnce(&mut Heap, T),
        run: impl FnOnce(
            &mut Machine,
            &dyn Fn(&mut Inputs) -> Result<Vec<Word>, Fault>,
        ) -> Result<T, Fault>,
    ) -> Result<T, DebugError> {
        let (t, i) = (site.task, site.frame);
        if self.site(m, Some(t), i).ok() != Some(site) {
            return Err(DebugError::BadFrame(format!(
                "frame {i} of task {t} changed since its site was read"
            )));
        }
        if let Some(why) = self.not_an_extension(m, ext) {
            return Err(DebugError::Diagnostics(vec![Diagnostic::new(
                "internal",
                format!("the program to evaluate is not an extension of the session's: {why}"),
            )]));
        }
        cache_liveness(m, &[(t, i)]);
        let args = {
            let m: &Machine = m;
            let (fun, p, map) = self.located(m, t, i)?;
            let fr = frame_ref(m, t, i);
            let at = map.scope(map.outermost(p.node));
            let held = locals(fun, &at, fr, &owned(m, fr, p));
            scope
                .iter()
                .map(|(binder, name, used)| {
                    let l = held.iter().find(|l| l.binder == *binder);
                    match l.and_then(|l| l.word) {
                        Some(w) if *used => Ok((w, l.and_then(|l| l.code))),
                        None if *used => Err(DebugError::Unavailable(format!(
                            "`{name}` is not available in this frame: it was moved or freed, or this closure does not capture it"
                        ))),
                        // Not read by the expression: any word does.
                        _ => Ok((Word::UNIT, None)),
                    }
                })
                .collect::<Result<Vec<_>, DebugError>>()?
        };

        // Each eval gets the run's limits afresh (not what is left of the run's budget), so a
        // session that ran out of steps or time can still be inspected. The request can halt it.
        let config = Config {
            halt: Some(halt),
            ..self.config.clone()
        };
        let mut budget = Budget::new(&config);
        let mut io = CapturedIo::with_limit(0);
        let mut sub = Machine::new(ext, &mut io, &config, &mut budget);
        sub.heap = std::mem::take(&mut m.heap);
        // Continuation ids name the session's slots or the sub-run's (V7): the paused
        // program's queued drops wait for it, and the sub-run's own are settled by its end.
        let queued = std::mem::take(&mut sub.heap.dropped);
        // Fresh objects never take an old slot, so a slot below the watermark is an object
        // the paused program made.
        let old_reuse = sub.heap.set_no_reuse(true);
        sub.guard = Some(Guard::Pure(sub.heap.watermark()));
        sub.next_id = m.next_id;
        let mut shared = Ok(());
        for (k, g) in m.globals.iter().enumerate() {
            // Computed base globals are shared; the others are recomputed by the sub-run.
            if let GState::Done(w) = *g
                && shared.is_ok()
            {
                shared = sub.heap.inc(w);
                if shared.is_ok() {
                    sub.globals[k] = GState::Done(w);
                }
            }
        }
        let out = shared.and_then(|()| {
            run(&mut sub, &|i: &mut Inputs| {
                // A `letrec` member is re-made from its group closure: a fresh closure the
                // probe owns, released like any argument. A failure (internal only) partway
                // releases the arguments built before it, which the run never takes.
                let mut built = Vec::with_capacity(args.len());
                for &(w, code) in args.iter() {
                    let r = match code {
                        None => i.heap().inc(w).map(|()| w),
                        Some(f) => remake(i.heap(), f, w),
                    };
                    match r {
                        Ok(w) => built.push(w),
                        Err(f) => {
                            for w in built {
                                // Already failing: a second fault adds nothing.
                                let _ = i.heap().dec(w);
                            }
                            return Err(f);
                        }
                    }
                }
                Ok(built)
            })
        });
        // A run that ended normally or unwound has released them; one cut short has not.
        let released = sub.release_globals();
        sub.heap.set_no_reuse(old_reuse);
        m.heap = std::mem::take(&mut sub.heap);
        m.heap.dropped = queued;
        match (out, released) {
            (Ok(v), Ok(())) => Ok(v),
            (Ok(v), Err(f)) => {
                discard(&mut m.heap, v);
                Err(self.eval_fault(f))
            }
            (Err(f), _) => Err(self.eval_fault(f)),
        }
    }
}
