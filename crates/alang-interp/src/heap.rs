//! The explicit heap: reference-counted objects (the ownership contract is in `alang_lower::ir`).

use std::rc::Rc;

use crate::budget::Fault;
use crate::code::Code;
use crate::value::{Decoded, Word};

#[derive(Debug, Clone, PartialEq)]
pub enum Obj {
    Ctor {
        tag: u32,
        fields: Vec<Word>,
    },
    Str(String),
    Float(f64),
    Array(Vec<Word>),
    Ref(Word),
    Closure {
        fun: u32,
        captured: Vec<Word>,
    },
    /// Quoted code: a leaf for reference counting (`Rc` shares its subterms).
    Code(Rc<Code>),
}

#[derive(Debug, Default)]
pub struct Heap {
    /// `None` is a freed slot.
    objs: Vec<Option<(u32, Obj)>>,
    free: Vec<usize>,
    live: usize,
    /// The approximate size of the live objects, in words (see [`Obj::words`]).
    words: usize,
    /// Test-only: never reuse a freed slot.
    no_reuse: bool,
}

impl Obj {
    /// This object's approximate size in words: a header, plus its fields or elements, or its
    /// bytes / 8 for a string.
    pub fn words(&self) -> usize {
        1 + match self {
            Obj::Ctor { fields: ws, .. } | Obj::Array(ws) | Obj::Closure { captured: ws, .. } => {
                ws.len()
            }
            Obj::Str(s) => s.len().div_ceil(8),
            Obj::Float(_) | Obj::Ref(_) => 1,
            Obj::Code(_) => 3,
        }
    }

    /// The words this object holds references to.
    fn children(&self) -> &[Word] {
        match self {
            Obj::Ctor { fields: ws, .. } | Obj::Array(ws) | Obj::Closure { captured: ws, .. } => ws,
            Obj::Ref(w) => std::slice::from_ref(w),
            Obj::Str(_) | Obj::Float(_) | Obj::Code(_) => &[],
        }
    }
}

impl Heap {
    pub fn new() -> Heap {
        Heap::default()
    }

    /// A heap that never hands out a freed slot again, so a use after free is a deterministic
    /// `internal` fault rather than an alias of a reused object. For tests.
    pub fn with_no_reuse() -> Heap {
        Heap {
            no_reuse: true,
            ..Heap::default()
        }
    }

    /// A new object holding one reference.
    pub fn alloc(&mut self, obj: Obj) -> Word {
        self.live += 1;
        self.words += obj.words();
        match self.free.pop() {
            Some(i) => {
                self.objs[i] = Some((1, obj));
                Word::ptr(i)
            }
            None => {
                self.objs.push(Some((1, obj)));
                Word::ptr(self.objs.len() - 1)
            }
        }
    }

    pub fn get(&self, w: Word) -> Option<&Obj> {
        match w.decode() {
            Decoded::Ptr(i) => self.objs.get(i)?.as_ref().map(|o| &o.1),
            _ => None,
        }
    }

    pub fn get_mut(&mut self, w: Word) -> Option<&mut Obj> {
        match w.decode() {
            Decoded::Ptr(i) => self.objs.get_mut(i)?.as_mut().map(|o| &mut o.1),
            _ => None,
        }
    }

    fn slot(&mut self, w: Word) -> Result<Option<&mut (u32, Obj)>, Fault> {
        match w.decode() {
            Decoded::Ptr(i) => match self.objs.get_mut(i) {
                Some(Some(o)) => Ok(Some(o)),
                _ => Err(Fault::internal(format!(
                    "reference count of a freed object (slot {i})"
                ))),
            },
            _ => Ok(None),
        }
    }

    /// Adds a reference. The count saturates at `u32::MAX`, which makes the object immortal.
    pub fn inc(&mut self, w: Word) -> Result<(), Fault> {
        self.inc_by(w, 1)
    }

    /// Adds `n` references at once, saturating like `inc`.
    pub fn inc_by(&mut self, w: Word, n: u32) -> Result<(), Fault> {
        if let Some(o) = self.slot(w)? {
            o.0 = o.0.saturating_add(n);
        }
        Ok(())
    }

    /// Test-only: sets an object's reference count.
    #[cfg(test)]
    fn set_count(&mut self, w: Word, n: u32) {
        self.slot(w).unwrap().unwrap().0 = n;
    }

    /// Drops a reference. Objects whose count reaches zero are freed, and so are their
    /// children in turn, iteratively.
    pub fn dec(&mut self, w: Word) -> Result<(), Fault> {
        let mut work = vec![w];
        while let Some(w) = work.pop() {
            let Some(o) = self.slot(w)? else { continue };
            if o.0 == u32::MAX {
                continue; // immortal
            }
            o.0 -= 1;
            if o.0 == 0 {
                let Decoded::Ptr(i) = w.decode() else {
                    unreachable!("slot() returned an object")
                };
                let (_, obj) = self.objs[i].take().expect("the slot was live");
                if !self.no_reuse {
                    self.free.push(i);
                }
                self.live -= 1;
                self.words = self.words.saturating_sub(obj.words());
                work.extend_from_slice(obj.children());
            }
        }
        Ok(())
    }

    /// Records that a live object grew by `n` words in place (an `array-push!`).
    pub fn grew(&mut self, n: usize) {
        self.words += n;
    }

    /// The approximate size of the live objects, in words.
    pub fn words(&self) -> usize {
        self.words
    }

    /// The number of objects alive.
    pub fn live(&self) -> usize {
        self.live
    }

    /// A word for debugging and test messages.
    pub fn describe(&self, w: Word) -> String {
        match w.decode() {
            Decoded::Ptr(_) => format!("{:?}", self.get(w)),
            d => format!("{d:?}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dec_to_zero_frees_recursively_and_reuses_slots() {
        let mut h = Heap::new();
        let s = h.alloc(Obj::Str("x".into()));
        let c = h.alloc(Obj::Ctor {
            tag: 1,
            fields: vec![s, Word::int(1)],
        });
        assert_eq!(h.live(), 2);
        h.inc(c).unwrap();
        h.dec(c).unwrap();
        assert_eq!(h.live(), 2);
        h.dec(c).unwrap();
        assert_eq!(h.live(), 0);
        assert!(h.get(s).is_none(), "the child was freed");
        let again = h.alloc(Obj::Float(1.0));
        assert_eq!(h.live(), 1);
        assert!(again == s || again == c, "freed slots are reused");
    }

    #[test]
    fn words_track_live_objects() {
        let mut h = Heap::new();
        let s = h.alloc(Obj::Str("x".repeat(80)));
        assert_eq!(h.words(), 11);
        let a = h.alloc(Obj::Array(vec![s, Word::int(1)]));
        assert_eq!(h.words(), 14);
        if let Some(Obj::Array(xs)) = h.get_mut(a) {
            xs.push(Word::int(2));
        }
        h.grew(1);
        assert_eq!(h.words(), 15);
        // Freeing the array releases its grown size, and its last reference to the string.
        h.dec(a).unwrap();
        assert_eq!(h.words(), 0);
    }

    #[test]
    fn no_reuse_never_hands_out_a_freed_slot() {
        let mut h = Heap::with_no_reuse();
        let a = h.alloc(Obj::Float(1.0));
        h.dec(a).unwrap();
        assert!(h.get(a).is_none());
        let b = h.alloc(Obj::Float(2.0));
        assert_ne!(a, b);
        assert!(h.get(a).is_none(), "the freed slot stays dead");
        assert_eq!(h.inc(a).unwrap_err().code, "internal");
    }

    #[test]
    fn counts_saturate_and_become_immortal() {
        let mut h = Heap::new();
        let a = h.alloc(Obj::Float(1.0));
        h.set_count(a, u32::MAX - 1);
        h.inc(a).unwrap();
        h.inc(a).unwrap();
        h.inc_by(a, 5).unwrap();
        for _ in 0..10 {
            h.dec(a).unwrap();
        }
        assert_eq!(h.live(), 1, "a saturated object is never freed");
        let b = h.alloc(Obj::Float(2.0));
        h.inc_by(b, 3).unwrap();
        h.dec(b).unwrap();
        h.dec(b).unwrap();
        h.dec(b).unwrap();
        assert_eq!(h.live(), 2);
        h.dec(b).unwrap();
        assert_eq!(h.live(), 1);
    }

    #[test]
    fn immediates_are_not_counted() {
        let mut h = Heap::new();
        h.inc(Word::int(3)).unwrap();
        h.dec(Word::ctor(0)).unwrap();
        assert_eq!(h.live(), 0);
    }

    #[test]
    fn double_free_is_an_error() {
        let mut h = Heap::new();
        let s = h.alloc(Obj::Str("x".into()));
        h.dec(s).unwrap();
        assert_eq!(h.dec(s).unwrap_err().code, "internal");
        assert_eq!(h.inc(s).unwrap_err().code, "internal");
    }

    #[test]
    fn freeing_a_long_list_uses_no_rust_stack() {
        let mut h = Heap::new();
        let mut l = Word::ctor(0);
        for i in 0..300_000 {
            l = h.alloc(Obj::Ctor {
                tag: 1,
                fields: vec![Word::int(i), l],
            });
        }
        h.dec(l).unwrap();
        assert_eq!(h.live(), 0);
    }

    #[test]
    fn shared_children_survive_until_their_last_parent() {
        let mut h = Heap::new();
        let s = h.alloc(Obj::Str("shared".into()));
        h.inc(s).unwrap();
        let a = h.alloc(Obj::Array(vec![s]));
        let r = h.alloc(Obj::Ref(s));
        h.dec(a).unwrap();
        assert!(h.get(s).is_some());
        h.dec(r).unwrap();
        assert_eq!(h.live(), 0);
    }
}
