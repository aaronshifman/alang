//! Watchpoints on the session thread (D2a B6–B8): pinning the Ref or Array a probe gives, and
//! stopping after a write that changes it.

use alang_lower::Program;
use alang_syntax::Diagnostic;

use super::hook::{DebugHook, Point, RETURNED_BYTES, show_budget};
use super::{DebugError, FrameSite, Stop, WatchInfo, WatchTarget};
use crate::budget::Fault;
use crate::control::Halt;
use crate::heap::{Heap, Obj};
use crate::machine::{Guard, Machine, Noted, Watched};
use crate::structural::{comparable, eq, show_raw};
use crate::value::Word;

/// What `Cmd::Watch` asks for (boxed: a `WatchTarget` holds a program).
pub(crate) struct WatchRequest {
    /// The frame, as `site` described it when the target was typed.
    pub(crate) site: FrameSite,
    pub(crate) target: WatchTarget,
    pub(crate) label: String,
    /// Stops the target's evaluation (the request's cancellation).
    pub(crate) halt: Halt,
}

fn diagnostic(code: &'static str, message: String) -> DebugError {
    DebugError::Diagnostics(vec![Diagnostic::new(code, message)])
}

/// `w` printed as a paused frame's values are, or `…` past the show budget.
fn shown(h: &Heap, prog: &Program, w: Word) -> String {
    show_raw(h, prog, w, RETURNED_BYTES, &mut show_budget()).unwrap_or_else(|_| "…".into())
}

/// What comparing a watched value before and after a write found (A4).
#[derive(Debug, Clone, Copy, PartialEq)]
enum Change {
    /// Equal by `eq`: no stop.
    Same,
    /// Different by `eq`.
    Changed,
    /// The values have no `eq` (functions, say): counted as changed.
    Uncomparable,
    /// Too large to compare within the show budget: counted as changed.
    TooLarge,
}

/// Compares the value before a write, `old`, with the value after it, `new`, by the
/// language's `eq` within the show budget.
fn changed(h: &Heap, prog: &Program, old: Word, new: Word) -> Change {
    let mut budget = show_budget();
    // `comparable` decides whether the values have `eq` (A4).
    match comparable(h, old, &mut budget) {
        Ok(true) => {}
        Ok(false) => return Change::Uncomparable,
        Err(_) => return Change::TooLarge,
    }
    match eq(h, prog, old, new, &mut budget) {
        Ok(true) => Change::Same,
        Ok(false) => Change::Changed,
        // `compare` refuses what it cannot compare as an internal fault (`new` may hold what
        // `old` did not); any such fault is treated as uncomparable, a fallback.
        Err(f) if f.code == "internal" => Change::Uncomparable,
        // Anything else is the budget running out.
        Err(_) => Change::TooLarge,
    }
}

impl DebugHook {
    /// The watch's id, its label, element and what it holds now.
    fn info(&self, m: &Machine, w: &Watched) -> WatchInfo {
        let value = match (w.index, m.heap.get(w.obj)) {
            (Some(i), Some(Obj::Array(xs))) if i < xs.len() => shown(&m.heap, m.prog, xs[i]),
            (Some(_), Some(Obj::Array(_))) => "(no such element yet)".into(),
            _ => shown(&m.heap, m.prog, w.obj),
        };
        WatchInfo {
            id: w.id,
            target: self.watch_labels.get(&w.id).cloned().unwrap_or_default(),
            index: w.index,
            value,
        }
    }

    /// `m.guard` for the watches it has: `Guard::Watch` only while there are some (B8).
    fn guard_watches(m: &mut Machine) {
        m.guard = if m.watches.list.is_empty() {
            None
        } else {
            Some(Guard::Watch)
        };
    }

    /// Evaluates the target in its frame and watches the object it gives (B6).
    pub(super) fn watch(
        &mut self,
        m: &mut Machine,
        r: WatchRequest,
    ) -> Result<WatchInfo, DebugError> {
        let WatchRequest {
            site,
            target,
            label,
            halt,
        } = r;
        // Objects the sub-run makes take slots from here on.
        let mark = m.heap.watermark();
        let w = self.run_probe_word(m, site, &target.ext, &target.scope, halt)?;
        let refused = if Heap::slot(w).is_some_and(|i| i >= mark) {
            Some(diagnostic(
                "debug.watch_fresh",
                "the expression made a new Ref or Array; watch one the program holds".into(),
            ))
        } else {
            match (m.heap.get(w), target.index) {
                (Some(Obj::Ref(_)), None) => None,
                (Some(Obj::Array(_)), None) => None,
                (Some(Obj::Array(xs)), Some(i)) if i < xs.len() => None,
                (Some(Obj::Array(xs)), Some(i)) => Some(diagnostic(
                    "debug.watch_index",
                    format!(
                        "the Array has {} elements; {i} is not one of them",
                        xs.len()
                    ),
                )),
                _ => Some(diagnostic(
                    "internal",
                    "the watch target is not a Ref or an Array".into(),
                )),
            }
        };
        if let Some(e) = refused {
            m.heap.dec(w).map_err(|f| self.internal(f))?;
            return Err(e);
        }
        // The reference the sub-run gave is the pin.
        self.next_watch += 1;
        let watched = Watched {
            id: self.next_watch,
            obj: w,
            index: target.index,
        };
        m.watches.list.push(watched);
        self.watch_labels.insert(watched.id, label);
        Self::guard_watches(m);
        Ok(self.info(m, &watched))
    }

    /// Removes watch `id`, releasing its object; whether there was one.
    pub(super) fn unwatch(&mut self, m: &mut Machine, id: u32) -> Result<bool, DebugError> {
        let Some(k) = m.watches.list.iter().position(|w| w.id == id) else {
            return Ok(false);
        };
        let w = m.watches.list.remove(k);
        self.watch_labels.remove(&id);
        Self::guard_watches(m);
        m.heap.dec(w.obj).map_err(|f| self.internal(f))?;
        Ok(true)
    }

    /// The watches, by id.
    pub(super) fn watches(&self, m: &Machine) -> Vec<WatchInfo> {
        m.watches.list.iter().map(|w| self.info(m, w)).collect()
    }

    /// Releases every watch and a write still pending: at the run's end, before its heap is
    /// checked for leaks.
    pub(super) fn release_watches(&mut self, m: &mut Machine) -> Result<(), Fault> {
        release_pending(m)?;
        for w in std::mem::take(&mut m.watches.list) {
            m.heap.dec(w.obj)?;
        }
        self.watch_labels.clear();
        Self::guard_watches(m);
        Ok(())
    }

    /// After a step: the write it made to a watched object, if any, stops the session when it
    /// changed the value (B7). The stop is the writing frame, just after the write.
    pub(super) fn written(&mut self, m: &mut Machine, w: Noted) -> Result<(), Fault> {
        let new = match (m.heap.get(w.obj), w.index) {
            (Some(Obj::Ref(x)), _) => *x,
            (Some(Obj::Array(xs)), Some(i)) if i < xs.len() => xs[i],
            _ => {
                if let Some(o) = w.old {
                    m.heap.dec(o)?;
                }
                return Err(Fault::internal("a watched write left no value"));
            }
        };
        let (change, compared) = match w.old {
            // A push always changes the Array; there is nothing to compare.
            None => (true, false),
            Some(old) => {
                let c = changed(&m.heap, m.prog, old, new);
                (c != Change::Same, c == Change::Changed)
            }
        };
        let values = change.then(|| {
            (
                w.old.map(|o| shown(&m.heap, m.prog, o)),
                shown(&m.heap, m.prog, new),
            )
        });
        if let Some(o) = w.old {
            m.heap.dec(o)?;
        }
        let Some((old, new)) = values else {
            return Ok(());
        };
        let prog = m.prog;
        let Some(fr) = m.frames.last() else {
            return Err(Fault::internal("a watched write ran in no frame"));
        };
        let fun = &prog.funs[fr.fun as usize];
        let node = fun.origin_before(fr.block, fr.pc);
        self.top = Point {
            node,
            finished: true,
        };
        let location = self.location(m, fun, node);
        let stop = Stop::Watched {
            watch: w.id,
            target: self.watch_labels.get(&w.id).cloned().unwrap_or_default(),
            index: w.index,
            old,
            new,
            compared,
            location,
        };
        // A watch stop is a stop: it takes a pending interrupt (as `before`'s stops do).
        self.interrupted = self.interrupt.is_requested() && self.interrupt.take();
        // A `finish` still to be reported (`pending_return`) is not this stop's: the step
        // resumed from here reports it at its first mark stop.
        let returning = self.pending_return;
        self.pause(m, stop, false)?;
        self.pending_return |= returning;
        Ok(())
    }

    /// A fault while handling a watch command, as the command's error.
    fn internal(&self, f: Fault) -> DebugError {
        diagnostic("internal", f.message)
    }
}

/// Releases the value a write noted and no hook compared: its primitive faulted.
pub(super) fn release_pending(m: &mut Machine) -> Result<(), Fault> {
    if let Some(Noted { old: Some(w), .. }) = m.watches.pending.take() {
        m.heap.dec(w)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use alang_store::Codebase;
    use alang_types::check_expr;

    use super::*;
    use crate::budget::{Budget, Config};
    use crate::machine::CapturedIo;

    /// A machine for `1`, for tests that drive its heap and watches directly.
    fn with_machine(f: impl FnOnce(&mut Machine)) {
        let cb = Codebase::open_in_memory().unwrap();
        let cx = cb.eval_context().unwrap();
        let e = alang_syntax::parse_expr("1").unwrap();
        let e = cx.resolve_expr(&Default::default(), &e).unwrap();
        let checked = check_expr(cx.env(), &e).unwrap();
        let prog = alang_lower::lower(&cb, &cx.convert(&checked).unwrap()).unwrap();
        let config = Config::default();
        let mut budget = Budget::new(&config);
        let mut io = CapturedIo::default();
        let mut m = Machine::new(&prog, &mut io, &config, &mut budget);
        f(&mut m);
    }

    /// A write noted and never compared (its primitive faulted) holds its old value; releasing
    /// it gives that reference back, so the old value is freed with its last holder.
    #[test]
    fn a_pending_write_is_released() {
        with_machine(|m| {
            let old = m.heap.alloc(Obj::Ref(Word::UNIT));
            let r = m.heap.alloc(Obj::Ref(old));
            // What `note_write` does: hold the old value for the hook.
            m.heap.inc(old).unwrap();
            m.watches.pending = Some(Noted {
                id: 1,
                obj: r,
                index: None,
                old: Some(old),
            });
            release_pending(m).unwrap();
            assert!(m.watches.pending.is_none());
            assert_eq!(m.heap.live(), 2);
            m.heap.dec(r).unwrap();
            assert_eq!(m.heap.live(), 0);
            // Nothing pending: nothing to do.
            release_pending(m).unwrap();
        });
    }

    /// Ordinary runs have no guard; a session's machine has `Guard::Watch` only while it has
    /// watches (B8).
    #[test]
    fn the_watch_guard_is_there_only_while_there_are_watches() {
        with_machine(|m| {
            assert_eq!(m.guard, None);
            m.watches.list.push(Watched {
                id: 1,
                obj: Word::UNIT,
                index: None,
            });
            DebugHook::guard_watches(m);
            assert_eq!(m.guard, Some(Guard::Watch));
            m.watches.list.clear();
            DebugHook::guard_watches(m);
            assert_eq!(m.guard, None);
        });
    }
}
