//! Frame inspection while paused: every live task's frames, their locations and locals (A11).

use std::rc::Rc;

use alang_store::NO_NODE;

use super::hook::{DebugHook, Top, at};
use super::{FrameInfo, TaskFrames};
use crate::budget::{Budget, Config};
use crate::machine::{Frame, Machine};
use crate::structural::show_bounded;
use crate::value::Decoded;

/// Frames kept per task: the innermost and the outermost (A12).
const INNER_FRAMES: usize = 48;
const OUTER_FRAMES: usize = 16;
/// Locals kept per frame (the innermost).
const MAX_LOCALS: usize = 32;
/// The most bytes of a local's value shown.
const LOCAL_BYTES: usize = 200;
/// The steps showing every local of one `frames` call may take.
const SHOW_STEPS: u64 = 100_000;

/// A local whose reference the frame no longer owns.
const MOVED: &str = "<moved>";

impl DebugHook {
    /// Every live task's frames, the paused task's first innermost.
    pub(super) fn frames(&self, m: &mut Machine) -> Vec<TaskFrames> {
        let mut budget = Budget::new(&Config {
            max_steps: SHOW_STEPS,
            ..Config::default()
        });
        let prog = m.prog;
        // Every function on a stack, so the rest reads the machine without changing it.
        let funs: Vec<_> = m
            .frames
            .iter()
            .chain(m.tasks.iter().flat_map(|t| &t.frames))
            .map(|fr| fr.fun)
            .collect();
        for f in funs {
            m.liveness
                .entry(f)
                .or_insert_with(|| Rc::new(alang_lower::liveness(&prog.funs[f as usize])));
        }
        let m: &Machine = m;
        (0..m.tasks.len() as u32)
            .filter_map(|t| {
                let current = t == m.cur;
                let frames = if current {
                    &m.frames
                } else {
                    &m.tasks[t as usize].frames
                };
                // A task that has ended has no frames.
                (!frames.is_empty()).then(|| self.task_frames(m, t, current, frames, &mut budget))
            })
            .collect()
    }

    /// Task `t`'s `frames` (outermost first), innermost first and elided in the middle.
    fn task_frames(
        &self,
        m: &Machine,
        t: u32,
        current: bool,
        frames: &[Frame],
        budget: &mut Budget,
    ) -> TaskFrames {
        let spawned_in = (t != 0).then(|| m.tasks[t as usize].site.clone());
        let n = frames.len();
        let elided = n.saturating_sub(INNER_FRAMES + OUTER_FRAMES);
        let mut infos = Vec::new();
        // Innermost first.
        for (i, fr) in frames.iter().rev().enumerate() {
            if i >= INNER_FRAMES && i < INNER_FRAMES + elided {
                continue;
            }
            let fun = &m.prog.funs[fr.fun as usize];
            // The paused task's top frame is where it stopped; others are inside a call.
            let top = if current && i == 0 {
                self.top
            } else {
                Top {
                    node: fun.origin_before(fr.block, fr.pc),
                    finished: false,
                }
            };
            infos.push(self.frame(m, t, spawned_in.clone(), fr, top, budget));
        }
        TaskFrames {
            task: t,
            spawned_in,
            current,
            frames: infos,
            elided,
        }
    }

    /// Frame `fr` of task `t`, at `top`.
    fn frame(
        &self,
        m: &Machine,
        t: u32,
        spawned_in: Option<String>,
        fr: &Frame,
        Top { node, finished }: Top,
        budget: &mut Budget,
    ) -> FrameInfo {
        let fun = &m.prog.funs[fr.fun as usize];
        let map = self
            .maps
            .of(fun)
            .filter(|map| node != NO_NODE && (node as usize) < map.len());
        let name = map.map_or_else(|| self.maps.fun_name(fun), |s| s.name().to_string());
        let location = at(t, spawned_in, map, node, name);
        let Some(map) = map else {
            return FrameInfo {
                location,
                locals: Vec::new(),
            };
        };
        let live = &m.liveness[&fr.fun];
        let owned = if finished {
            alang_lower::owned_between(fun, live, fr.block, fr.pc)
        } else {
            alang_lower::owned_at(fun, live, fr.block, fr.pc)
        };
        let mut locals: Vec<(String, String)> = map
            .scope(map.outermost(node))
            .into_iter()
            .filter_map(|(binder, name)| {
                let &(v, _) = fun.binders.iter().find(|(_, b)| *b == binder)?;
                let w = fr.locals[v as usize];
                let shown = match w.decode() {
                    Decoded::Ptr(_) if !owned.contains(&v) => MOVED.to_string(),
                    _ => show_bounded(&m.heap, m.prog, w, LOCAL_BYTES, budget)
                        .unwrap_or_else(|_| "…".into()),
                };
                Some((name, shown))
            })
            .collect();
        let extra = locals.len().saturating_sub(MAX_LOCALS);
        locals.drain(..extra);
        FrameInfo { location, locals }
    }
}
