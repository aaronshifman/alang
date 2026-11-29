//! Canonical-via at run time (L1 A6): the machine's structural walks see a canonical type's
//! values through its canonical function, run as a nested call of the current task.

use alang_lower::{CanonInfo, FunId, Program};

use crate::budget::{Budget, Fault};
use crate::heap::{Heap, Obj};
use crate::machine::{Machine, Ret, Step, heap_full};
use crate::structural::Walk;
use crate::tasks::Unwind;
use crate::value::{Decoded, Word};

/// The most canonical calls that run one inside another (A6).
pub(crate) const MAX_CANON_DEPTH: u32 = 64;

impl<'p> Machine<'p, '_, '_> {
    /// The canonical function of `w`'s type, when `w` is a constructor of such a type.
    pub(crate) fn canon_of(&self, w: Word) -> Option<&'p CanonInfo> {
        let tag = match w.decode() {
            Decoded::Ctor(id) => id,
            Decoded::Ptr(_) => match self.heap.get(w) {
                Some(Obj::Ctor { tag, .. }) => *tag,
                _ => return None,
            },
            _ => return None,
        };
        let prog: &'p Program = self.prog;
        let k = prog.ctor_canon.get(tag as usize).copied().flatten()?;
        prog.canon.get(k as usize)
    }

    /// Runs `fun` on `arg` (owned) to its end in the current task (A6) and returns its value
    /// (owned). A fault inside unwinds the call's own frames and is returned, located there.
    /// Debugger hooks don't see the call's steps, and its frame moves aren't tracked.
    ///
    /// A fault inside unwinds through `begin_unwind`, which acts on the whole task (its timers,
    /// its socket waits): the caller must raise the returned fault in this same task.
    pub(crate) fn call_nested(&mut self, fun: FunId, arg: Word) -> Result<Word, Fault> {
        if self.canon_depth >= MAX_CANON_DEPTH {
            self.heap.dec(arg)?;
            return Err(Fault::new(
                "eval.stack_overflow",
                format!(
                    "canonical functions run more than {MAX_CANON_DEPTH} deep, one inside another"
                ),
            ));
        }
        // Walks run in primitives, never while the task unwinds.
        debug_assert!(self.task().unwinding.is_none());
        self.push(fun, &[arg], Ret::Nested)?;
        self.canon_depth += 1;
        let moves = std::mem::replace(&mut self.track_moves, false);
        let r = loop {
            match self.step() {
                Ok(Step::Go) => {
                    if self.heap.words() > self.max_heap_words {
                        break Err(self.located(heap_full(self.heap.words(), self.max_heap_words)));
                    }
                }
                Ok(Step::NestedDone(w)) => break Ok(w),
                Ok(Step::NestedUnwound) => {
                    break match self.task_mut().unwinding.take() {
                        Some(Unwind::Fault(f)) => Err(f),
                        _ => Err(Fault::internal("a nested call unwound without a fault")),
                    };
                }
                Ok(_) => break Err(Fault::internal("a canonical function yielded")),
                Err(f) if f.ends_run() => break Err(self.located(f)),
                Err(f) => {
                    let f = self.located(f);
                    self.begin_unwind(Unwind::Fault(f));
                }
            }
        };
        self.track_moves = moves;
        self.canon_depth -= 1;
        r
    }

    /// `v` shown (cut at `max`): through canonical functions when the program has any.
    pub(crate) fn show_value(&mut self, v: Word, max: Option<usize>) -> Result<String, Fault> {
        if self.prog.canon.is_empty() {
            let budget = &mut *self.budget;
            return match max {
                Some(n) => crate::structural::show_raw(&self.heap, self.prog, v, n, budget),
                None => crate::structural::show(&self.heap, self.prog, v, budget),
            };
        }
        crate::structural::show_in(self, v, max)
    }
}

impl<'p> Walk<'p> for Machine<'p, '_, '_> {
    fn parts(&mut self) -> (&Heap, &'p Program, &mut Budget) {
        (&self.heap, self.prog, &mut *self.budget)
    }

    /// `call_nested` on a borrowed `w`, through its type's canonical function.
    fn canonical(&mut self, w: Word) -> Result<Option<(Word, Option<&'p str>)>, Fault> {
        let Some(c) = self.canon_of(w) else {
            return Ok(None);
        };
        self.heap.inc(w)?;
        Ok(Some((self.call_nested(c.fun, w)?, c.via.as_deref())))
    }

    fn release(&mut self, w: Word) -> Result<(), Fault> {
        self.heap.dec(w)
    }
}
