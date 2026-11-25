//! `debug_eval` on the session thread (A14, A15): a probe's function, lowered as an extension
//! of the session's program, applied to a paused frame's binders in the paused heap.

use alang_lower::{Fun, Program};
use alang_store::{Binder, NO_NODE, SourceMap};
use alang_syntax::Diagnostic;

use super::hook::{DebugHook, Point};
use super::inspect::{cache_liveness, locals, owned, task_frames};
use super::{DebugError, FrameSite};
use crate::heap::Heap;
use crate::machine::{CapturedIo, Frame, GState, Machine, NoHook, Outcome};
use crate::structural::show_bounded;
use crate::tasks::TaskId;
use crate::value::Word;

/// The most bytes of an evaluated value shown.
const VALUE_BYTES: usize = 10_000;

/// What `Cmd::Eval` asks for (boxed: a `Program` is large).
pub(crate) struct EvalRequest {
    pub(crate) task: Option<u32>,
    pub(crate) frame: usize,
    pub(crate) ext: Program,
    pub(crate) scope: Vec<(Binder, String, bool)>,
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
            member: fun.origin,
            node: p.node,
        })
    }

    /// Runs `r.ext`'s entry (a probe's function) applied to the frame's binders, on a
    /// sub-machine that borrows the paused heap (A14) and refuses effects (A15). The session's
    /// machine is left as it was: a sub-run that ends or unwinds gives back every reference it
    /// took. One cut short by a fault that ends a run (its step budget, the heap limit) leaves
    /// its frames' references held, so their objects stay allocated until the session ends;
    /// nothing is freed early.
    pub(super) fn eval(&self, m: &mut Machine, r: EvalRequest) -> Result<String, DebugError> {
        let (t, i) = frame_of(m, r.task, r.frame)?;
        cache_liveness(m, &[(t, i)]);
        let args = {
            let m: &Machine = m;
            let (fun, p, map) = self.located(m, t, i)?;
            let fr = frame_ref(m, t, i);
            let held = locals(fun, map, p.node, fr, &owned(m, fr, p));
            r.scope
                .iter()
                .map(|(binder, name, used)| {
                    match held.iter().find(|l| l.binder == *binder).and_then(|l| l.word) {
                        Some(w) if *used => Ok(w),
                        None if *used => Err(DebugError::Unavailable(format!(
                            "`{name}` is not available in this frame: it was moved or freed, or this closure does not capture it"
                        ))),
                        // Not read by the expression: any word does.
                        _ => Ok(Word::UNIT),
                    }
                })
                .collect::<Result<Vec<Word>, DebugError>>()?
        };

        let ext = r.ext;
        let mut budget = (*m.budget).clone();
        let mut io = CapturedIo::with_limit(0);
        let mut sub = Machine::new(&ext, &mut io, &self.config, &mut budget);
        sub.heap = std::mem::take(&mut m.heap);
        // Fresh objects never take an old slot, so a slot below the watermark is an object
        // the paused program made.
        let old_reuse = sub.heap.set_no_reuse(true);
        sub.pure = Some(sub.heap.watermark());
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
        let out = match shared {
            Err(f) => Err(f),
            Ok(()) => sub.run_with(&mut NoHook, &|h: &mut Heap| {
                for &w in &args {
                    h.inc(w)?;
                }
                Ok(args.clone())
            }),
        };
        let shown = match out {
            Ok(Outcome::Value(w)) => {
                let s = show_bounded(&sub.heap, &ext, w, VALUE_BYTES, &mut *sub.budget);
                let freed = sub.heap.dec(w);
                s.and_then(|s| freed.map(|()| s))
            }
            Ok(Outcome::Exited(_)) => Err(crate::budget::Fault::internal(
                "a pure expression exited the program",
            )),
            Err(f) => Err(f),
        };
        // A run that ended normally or unwound has released them; one cut short has not.
        let released = sub.release_globals();
        sub.heap.set_no_reuse(old_reuse);
        m.heap = std::mem::take(&mut sub.heap);
        match shown.and_then(|s| released.map(|()| s)) {
            Ok(s) => Ok(s),
            Err(f) if f.code == "debug.eval_effect" => Err(DebugError::Effect(f.message)),
            Err(f) => Err(DebugError::Diagnostics(vec![Diagnostic::new(
                f.code, f.message,
            )])),
        }
    }
}
