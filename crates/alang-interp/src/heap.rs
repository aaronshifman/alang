//! The explicit heap. Every object carries a reference count, which Plan 5b maintains;
//! in 5a it stays 1 and nothing is freed.

use crate::value::{Decoded, Word};

#[derive(Debug, Clone, PartialEq)]
pub enum Obj {
    Ctor { tag: u32, fields: Vec<Word> },
    Str(String),
    Float(f64),
    Array(Vec<Word>),
    Ref(Word),
    Closure { fun: u32, captured: Vec<Word> },
}

#[derive(Debug, Default)]
pub struct Heap {
    objs: Vec<(u32, Obj)>,
}

impl Heap {
    pub fn new() -> Heap {
        Heap::default()
    }

    pub fn alloc(&mut self, obj: Obj) -> Word {
        self.objs.push((1, obj));
        Word::ptr(self.objs.len() - 1)
    }

    pub fn get(&self, w: Word) -> Option<&Obj> {
        match w.decode() {
            Decoded::Ptr(i) => self.objs.get(i).map(|o| &o.1),
            _ => None,
        }
    }

    pub fn get_mut(&mut self, w: Word) -> Option<&mut Obj> {
        match w.decode() {
            Decoded::Ptr(i) => self.objs.get_mut(i).map(|o| &mut o.1),
            _ => None,
        }
    }

    /// The number of objects allocated (5b: the number alive).
    pub fn live(&self) -> usize {
        self.objs.len()
    }

    /// A word for debugging and test messages.
    pub fn describe(&self, w: Word) -> String {
        match w.decode() {
            Decoded::Ptr(_) => format!("{:?}", self.get(w)),
            d => format!("{d:?}"),
        }
    }
}
