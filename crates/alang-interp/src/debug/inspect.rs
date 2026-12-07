//! Frame inspection while paused: every live task's frames, their locations and locals (A11).

use std::rc::Rc;

use alang_lower::{Fun, FunId, Var};
use alang_store::{Binder, NO_NODE};

use super::hook::{DebugHook, Point, at, show_budget};
use super::{FrameInfo, TaskFrames};
use crate::budget::{Budget, Fault};
use crate::heap::{Heap, Obj};
use crate::machine::{Frame, Machine, owned_in};
use crate::structural::show_raw;
use crate::tasks::{State, TaskId, Wait};
use crate::value::{Decoded, Word};

/// Frames kept per task: the innermost and the outermost (A12).
const INNER_FRAMES: usize = 48;
const OUTER_FRAMES: usize = 16;
/// Locals kept per frame (the innermost).
const MAX_LOCALS: usize = 32;
/// The most bytes of a local's value shown.
const LOCAL_BYTES: usize = 200;

/// A local whose reference the frame no longer owns.
const MOVED: &str = "<moved>";

/// A binder in scope at a frame's node that the frame holds.
pub(super) struct Local {
    pub(super) binder: Binder,
    pub(super) name: String,
    /// `None`: a reference the frame no longer owns (moved or freed).
    pub(super) word: Option<Word>,
    /// A `letrec` member (`Fun::members`): `word` is a closure of its group, and the member's
    /// value is the closure of this function over its captures (`remake`). Shown and shaped
    /// as the group closure: every closure shows and shapes alike.
    pub(super) code: Option<FunId>,
}

/// Whether frame `i` (from the innermost) of a task with `n` frames is outside the elided gap.
fn kept(n: usize, i: usize) -> bool {
    let elided = n.saturating_sub(INNER_FRAMES + OUTER_FRAMES);
    i < INNER_FRAMES || i >= INNER_FRAMES + elided
}

/// Task `t`'s frames, outermost first: the machine's while it runs, its own otherwise.
pub(super) fn task_frames<'m>(m: &'m Machine, t: TaskId) -> &'m [Frame] {
    if t == m.cur {
        &m.frames
    } else {
        &m.tasks[t as usize].frames
    }
}

/// Where the top frame `fr` of task `t` is when no stop put it there. A task parked on a
/// `Retry` (its pc rewound to the waiting statement), or runnable but not running (it yielded
/// after a statement, was woken from a `Retry`, or has not started), is between statements, at
/// the one it runs next. Otherwise (running, waiting on a group, unwinding) it is inside the
/// statement before its pc.
pub(super) fn resting_point(m: &Machine, t: TaskId, fr: &Frame) -> Point {
    let task = &m.tasks[t as usize];
    let fun = &m.prog.funs[fr.fun as usize];
    let between = task.unwinding.is_none()
        && task.resume.is_none()
        && match task.state {
            State::Parked(Wait::Retry(..)) => true,
            State::Runnable => t != m.cur,
            State::Parked(_) | State::Done => false,
        };
    if between {
        let o = &fun.blocks[fr.block as usize].origins;
        Point {
            node: o[fr.pc.min(o.len() - 1)],
            finished: true,
        }
    } else {
        inside(fun, fr)
    }
}

/// A frame paused inside the statement before its pc (a call, or a faulting primitive).
fn inside(fun: &Fun, fr: &Frame) -> Point {
    Point {
        node: fun.origin_before(fr.block, fr.pc),
        finished: false,
    }
}

/// The references `fr` owns at `p`. `liveness` of its function must be cached in `m`.
pub(super) fn owned(m: &Machine, fr: &Frame, p: Point) -> Vec<Var> {
    let fun = &m.prog.funs[fr.fun as usize];
    let live = &m.liveness[&fr.fun];
    owned_in(fun, live, fr.block, fr.pc, p.finished)
}

/// Caches `liveness` of each function in `frames`.
pub(super) fn cache_liveness(m: &mut Machine, frames: &[(TaskId, usize)]) {
    let prog = m.prog;
    for &(t, i) in frames {
        let fs = task_frames(m, t);
        let f = fs[fs.len() - 1 - i].fun;
        m.liveness
            .entry(f)
            .or_insert_with(|| Rc::new(alang_lower::liveness(&prog.funs[f as usize])));
    }
}

/// The binders in `scope` that `fr` (a frame of `fun`) holds, outermost first; binders it does
/// not hold (not captured by this closure) are absent.
pub(super) fn locals(
    fun: &Fun,
    scope: &[(Binder, String)],
    fr: &Frame,
    owned: &[Var],
) -> Vec<Local> {
    scope
        .iter()
        .filter_map(|(binder, name)| {
            let (var, code) = match fun.binders.iter().find(|(_, b)| b == binder) {
                Some(&(var, _)) => (var, None),
                None => {
                    let &(var, _, f) = fun.members.iter().find(|(_, b, _)| b == binder)?;
                    (var, Some(f))
                }
            };
            let w = fr.locals[var as usize];
            let word = match w.decode() {
                Decoded::Ptr(_) if !owned.contains(&var) => None,
                _ => Some(w),
            };
            Some(Local {
                binder: *binder,
                name: name.clone(),
                word,
                code,
            })
        })
        .collect()
}

/// The value of `letrec` member `f` over `group`, a closure of its group: a new closure of `f`
/// over the group's captures, with one reference, which the caller owns.
pub(super) fn remake(h: &mut Heap, f: FunId, group: Word) -> Result<Word, Fault> {
    let Some(Obj::Closure { captured, .. }) = h.get(group) else {
        return Err(Fault::internal("a letrec member's group is not a closure"));
    };
    let captured = captured.clone();
    for &w in &captured {
        h.inc(w)?;
    }
    Ok(h.alloc(Obj::Closure { fun: f, captured }))
}

/// Of `held` (binders the frame holds of `scope`), those an expression's names would resolve
/// to: the innermost binder of each name in `scope` (D1.5, N2).
pub(super) fn visible(scope: &[(Binder, String)], held: Vec<Local>) -> Vec<Local> {
    held.into_iter()
        .filter(|l| {
            scope
                .iter()
                .rev()
                .find(|(_, n)| *n == l.name)
                .map(|(b, _)| *b)
                == Some(l.binder)
        })
        .collect()
}

impl DebugHook {
    /// Every live task's frames, in task order. The paused task's locals are shown first, so
    /// they get the show budget first.
    pub(super) fn frames(&self, m: &mut Machine) -> Vec<TaskFrames> {
        let mut order: Vec<TaskId> = (0..m.tasks.len() as TaskId).collect();
        order.sort_by_key(|t| *t != m.cur);
        let window: Vec<(TaskId, usize)> = order
            .iter()
            .flat_map(|&t| {
                let n = task_frames(m, t).len();
                (0..n).filter(move |&i| kept(n, i)).map(move |i| (t, i))
            })
            .collect();
        cache_liveness(m, &window);
        let m: &Machine = m;
        let mut budget = show_budget();
        let mut out: Vec<TaskFrames> = order
            .into_iter()
            // A task that has ended has no frames.
            .filter(|&t| !task_frames(m, t).is_empty())
            .map(|t| self.task(m, t, &mut budget))
            .collect();
        out.sort_by_key(|tf| tf.task);
        out
    }

    /// Task `t`'s frames, innermost first and elided in the middle.
    fn task(&self, m: &Machine, t: TaskId, budget: &mut Budget) -> TaskFrames {
        let current = t == m.cur;
        let spawned_in = (t != 0).then(|| m.tasks[t as usize].site.clone());
        let frames = task_frames(m, t);
        let n = frames.len();
        let infos = frames
            .iter()
            .rev()
            .enumerate()
            .filter(|&(i, _)| kept(n, i))
            .map(|(i, fr)| {
                let p = self.frame_point(m, t, i, fr);
                self.frame(m, t, i, fr, p, budget)
            })
            .collect();
        TaskFrames {
            task: t,
            spawned_in,
            current,
            frames: infos,
            elided: n.saturating_sub(INNER_FRAMES + OUTER_FRAMES),
        }
    }

    /// Where frame `i` (from the innermost) of task `t` is: the paused stop for the paused
    /// task's top frame, the task's resting point for another task's top frame, and inside a
    /// call for every frame below a top one.
    pub(super) fn frame_point(&self, m: &Machine, t: TaskId, i: usize, fr: &Frame) -> Point {
        match (i, t == m.cur) {
            (0, true) => self.top,
            (0, false) => resting_point(m, t, fr),
            _ => inside(&m.prog.funs[fr.fun as usize], fr),
        }
    }

    /// Frame `fr` (`index` from the innermost) of task `t` at `p`, formatted.
    fn frame(
        &self,
        m: &Machine,
        t: TaskId,
        index: usize,
        fr: &Frame,
        p: Point,
        budget: &mut Budget,
    ) -> FrameInfo {
        let fun = &m.prog.funs[fr.fun as usize];
        let spawned_in = (t != 0).then(|| m.tasks[t as usize].site.clone());
        let node = p.node;
        let map = self
            .maps
            .of(fun)
            .filter(|map| node != NO_NODE && (node as usize) < map.len());
        let name = map.map_or_else(|| self.maps.fun_name(fun), |s| s.name().to_string());
        let location = at(t, spawned_in, map, node, name);
        let Some(map) = map else {
            return FrameInfo {
                index,
                location,
                locals: Vec::new(),
            };
        };
        let owned = owned(m, fr, p);
        let scope = map.scope(map.outermost(node));
        let mut locals: Vec<(String, String)> = locals(fun, &scope, fr, &owned)
            .into_iter()
            .map(|l| {
                let shown = match l.word {
                    None => MOVED.to_string(),
                    Some(w) => show_raw(&m.heap, m.prog, w, LOCAL_BYTES, budget)
                        .unwrap_or_else(|_| "…".into()),
                };
                (l.name, shown)
            })
            .collect();
        let extra = locals.len().saturating_sub(MAX_LOCALS);
        locals.drain(..extra);
        FrameInfo {
            index,
            location,
            locals,
        }
    }
}
