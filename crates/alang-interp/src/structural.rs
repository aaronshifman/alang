//! The structural builtins. `eq`, `compare`, `hash` and `show` walk self-describing values with
//! explicit stacks: no Rust recursion, and every node visited costs one budget step.

use std::cmp::Ordering;
use std::collections::HashSet;

use alang_lower::Program;
use alang_syntax::Sexpr;

use crate::budget::{Budget, Fault};
use crate::code;
use crate::heap::{Heap, Obj, Sock};
use crate::net;
use crate::value::{Decoded, Word};

/// A constructor value's id and fields, whether it is an immediate or on the heap.
fn ctor_parts(h: &Heap, w: Word) -> Option<(u32, &[Word])> {
    match w.decode() {
        Decoded::Ctor(id) => Some((id, &[])),
        Decoded::Ptr(_) => match h.get(w) {
            Some(Obj::Ctor { tag, fields }) => Some((*tag, fields)),
            _ => None,
        },
        _ => None,
    }
}

/// A float as `eq`, `compare` and `hash` see it (A23): every NaN, whatever its sign or payload,
/// is the one positive quiet NaN, which `total_cmp` orders after `inf`. Every other float keeps
/// its bits, so `-0.0` and `0.0` stay distinct.
fn canon_float(x: f64) -> f64 {
    if x.is_nan() { f64::NAN } else { x }
}

/// What a walk reads, and how it sees a canonical type's values (L1 A6). The raw walks see
/// none (`Raw`); the machine's see them through their canonical functions (`canon.rs`).
pub(crate) trait Walk<'p> {
    /// The heap, the program and the budget, borrowed together.
    fn parts(&mut self) -> (&Heap, &'p Program, &mut Budget);
    /// When `w` is a constructor of a canonical type: its canonical value (owned, given to
    /// `release` once the walk is done with it) and the generate-via name `show` prints
    /// before it.
    fn canonical(&mut self, w: Word) -> Result<Option<(Word, Option<&'p str>)>, Fault>;
    fn release(&mut self, w: Word) -> Result<(), Fault>;
    fn budget(&mut self) -> &mut Budget {
        self.parts().2
    }
}

/// A walk over the representation: no canonical functions.
struct Raw<'a, 'p> {
    h: &'a Heap,
    prog: &'p Program,
    budget: &'a mut Budget,
}

impl<'p> Walk<'p> for Raw<'_, 'p> {
    fn parts(&mut self) -> (&Heap, &'p Program, &mut Budget) {
        (self.h, self.prog, self.budget)
    }
    fn canonical(&mut self, _: Word) -> Result<Option<(Word, Option<&'p str>)>, Fault> {
        Ok(None)
    }
    fn release(&mut self, _: Word) -> Result<(), Fault> {
        Ok(())
    }
}

/// The canonical values a walk holds, innermost last. A walk pushes a `release` marker below
/// each canonical subtree, so its values go as soon as that subtree is done (as natively);
/// `holding` releases what an early end left.
type Held = Vec<Word>;

/// Releases the innermost `n` held values.
fn release_last<'p>(walk: &mut impl Walk<'p>, held: &mut Held, n: usize) -> Result<(), Fault> {
    for x in held.split_off(held.len() - n).into_iter().rev() {
        walk.release(x)?;
    }
    Ok(())
}

/// Runs `body` with an empty `Held`, then releases what it left, however it ended: every value,
/// the body's own fault first, then the first release's.
fn holding<'p, W: Walk<'p>, T>(
    walk: &mut W,
    body: impl FnOnce(&mut W, &mut Held) -> Result<T, Fault>,
) -> Result<T, Fault> {
    let mut held = Vec::new();
    let r = body(walk, &mut held);
    let mut released = Ok(());
    for x in held.into_iter().rev() {
        if let Err(f) = walk.release(x) {
            released = released.and(Err(f));
        }
    }
    r.and_then(|t| released.map(|()| t))
}

/// The Ref and Array objects a walk is inside, by heap slot, innermost last (A1 §2.5, H-3):
/// entered on the way down and left once their contents are done, so meeting one again is a
/// cycle, while the same object twice side by side is not. A walk leaves them in the order it
/// entered them, so leaving pops. The stack's first `PATH_SCAN` entries live inline in `first`,
/// the rest in `more`; while none has gone past `first`, membership is a scan of it, with no
/// allocation (A1-B), and from then on a set (as runtime.c's), so a long chain of Refs costs O(1)
/// per entry. Only Ref/Array values touch it.
#[derive(Default)]
struct OnPath {
    first: [usize; PATH_SCAN],
    len: usize,
    more: Vec<usize>,
    set: Option<HashSet<usize>>,
}

const PATH_SCAN: usize = 16;

impl OnPath {
    /// Enters `w` (a Ref or Array); false when it is already on the path (a cycle).
    fn enter(&mut self, w: Word) -> bool {
        let slot = Heap::slot(w).expect("a Ref or Array is always a pointer");
        if self.set.is_none() && self.len < PATH_SCAN {
            if self.first[..self.len].contains(&slot) {
                return false;
            }
            self.first[self.len] = slot;
            self.len += 1;
            return true;
        }
        self.enter_deep(slot)
    }
    /// `enter` once `first` is full or the set exists.
    #[cold]
    fn enter_deep(&mut self, slot: usize) -> bool {
        match &mut self.set {
            Some(set) => {
                if !set.insert(slot) {
                    return false;
                }
            }
            None => {
                if self.first.contains(&slot) {
                    return false;
                }
                let set = self.first.iter().copied().chain([slot]).collect();
                self.set = Some(set);
            }
        }
        if self.len < PATH_SCAN {
            self.first[self.len] = slot;
        } else {
            self.more.push(slot);
        }
        self.len += 1;
        true
    }
    /// Leaves `w`, the innermost object on the path.
    fn leave(&mut self, w: Word) {
        let Some(len) = self.len.checked_sub(1) else {
            debug_assert!(false, "a walk leaves only what it entered");
            return;
        };
        self.len = len;
        let slot = if len < PATH_SCAN {
            self.first[len]
        } else {
            self.more
                .pop()
                .expect("len > PATH_SCAN implies more is non-empty")
        };
        debug_assert_eq!(
            Some(slot),
            Heap::slot(w),
            "a walk leaves in reverse order of entering"
        );
        if let Some(set) = &mut self.set {
            set.remove(&slot);
        }
    }
}

/// `op` met a Ref or Array inside itself.
fn cyclic(op: &'static str) -> Fault {
    Fault::new(
        "eval.cyclic_value",
        format!("`{op}` reached a cyclic value: a Ref or Array that contains itself"),
    )
}

/// Whether two values are equal by their representation (never through canonical functions).
pub fn eq(h: &Heap, prog: &Program, a: Word, b: Word, budget: &mut Budget) -> Result<bool, Fault> {
    // On canonical floats total_cmp is Equal exactly when the bits are equal, so this is `eq` by
    // `to_bits` on floats, every NaN one value.
    Ok(compare_in(&mut Raw { h, prog, budget }, a, b, "eq")? == Ordering::Equal)
}

/// Whether `eq` can compare `w`: it holds no function, continuation or other value `eq`
/// refuses (`compare` would refuse it however the other side looks, unless they are the same
/// word). A debug watch on values without `eq` stops on every write (D2a A4).
pub(crate) fn comparable(h: &Heap, w: Word, budget: &mut Budget) -> Result<bool, Fault> {
    let mut work = vec![w];
    while let Some(w) = work.pop() {
        budget.charge()?;
        if Heap::slot(w).is_none() {
            continue;
        }
        match h.get(w) {
            Some(Obj::Ctor { fields: ws, .. } | Obj::Array(ws)) => work.extend(ws),
            Some(Obj::Ref(x)) => work.push(*x),
            Some(Obj::Str(_) | Obj::Bytes(_) | Obj::Float(_) | Obj::Code(_)) => {}
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// The order of two values by their representation (never through canonical functions).
pub fn compare(
    h: &Heap,
    prog: &Program,
    a: Word,
    b: Word,
    budget: &mut Budget,
) -> Result<Ordering, Fault> {
    compare_in(&mut Raw { h, prog, budget }, a, b, "compare")
}

/// `compare`, a canonical constructor replaced by its canonical value before the other cases
/// (the left side's first, A6). Equal words are equal without a canonical call (A10), and
/// without a cycle check (A1 Q5). `op` (`eq` or `compare`) names the builtin in a cycle's fault.
pub(crate) fn compare_in<'p>(
    walk: &mut impl Walk<'p>,
    a: Word,
    b: Word,
    op: &'static str,
) -> Result<Ordering, Fault> {
    holding(walk, |walk, held| compare_walk(walk, a, b, held, op))
}

fn compare_walk<'p>(
    walk: &mut impl Walk<'p>,
    a: Word,
    b: Word,
    held: &mut Held,
    op: &'static str,
) -> Result<Ordering, Fault> {
    enum Item {
        Pair(Word, Word),
        /// Arrays whose elements compared equal: the shorter is less.
        Len(usize, usize),
        /// A canonical pair compared equal: release it.
        Release,
        /// A pair of Refs or Arrays whose contents compared equal: off the paths (no step).
        Leave(Word, Word),
    }
    let (mut left, mut right) = (OnPath::default(), OnPath::default());
    let mut stack = vec![Item::Pair(a, b)];
    while let Some(item) = stack.pop() {
        let (a, b) = match item {
            Item::Release => {
                release_last(walk, held, 2)?;
                continue;
            }
            Item::Leave(a, b) => {
                left.leave(a);
                right.leave(b);
                continue;
            }
            Item::Len(x, y) => {
                walk.budget().charge()?;
                match x.cmp(&y) {
                    Ordering::Equal => continue,
                    o => return Ok(o),
                }
            }
            Item::Pair(a, b) => {
                walk.budget().charge()?;
                (a, b)
            }
        };
        if a == b {
            continue;
        }
        if let Some((ca, _)) = walk.canonical(a)? {
            held.push(ca);
            let Some((cb, _)) = walk.canonical(b)? else {
                return Err(Fault::internal(
                    "compare met a canonical value and one of another type",
                ));
            };
            held.push(cb);
            stack.push(Item::Release);
            stack.push(Item::Pair(ca, cb));
            continue;
        }
        let (h, prog, budget) = walk.parts();
        let o = match (a.decode(), b.decode()) {
            (Decoded::Int(x), Decoded::Int(y)) => x.cmp(&y),
            (Decoded::Char(x), Decoded::Char(y)) => x.cmp(&y),
            (Decoded::Bool(x), Decoded::Bool(y)) => x.cmp(&y),
            (Decoded::Unit, Decoded::Unit) => Ordering::Equal,
            _ => {
                if let (Some((ta, fa)), Some((tb, fb))) = (ctor_parts(h, a), ctor_parts(h, b)) {
                    if ta != tb {
                        ta.cmp(&tb)
                    } else {
                        for (x, y) in fa.iter().zip(fb).rev() {
                            stack.push(Item::Pair(*x, *y));
                        }
                        Ordering::Equal
                    }
                } else {
                    match (h.get(a), h.get(b)) {
                        (Some(Obj::Str(x)), Some(Obj::Str(y))) => x.as_bytes().cmp(y.as_bytes()),
                        (Some(Obj::Bytes(x)), Some(Obj::Bytes(y))) => {
                            x.as_slice().cmp(y.as_slice())
                        }
                        (Some(Obj::Float(x)), Some(Obj::Float(y))) => {
                            canon_float(*x).total_cmp(&canon_float(*y))
                        }
                        (Some(Obj::Array(x)), Some(Obj::Array(y))) => {
                            if !left.enter(a) || !right.enter(b) {
                                return Err(cyclic(op));
                            }
                            stack.push(Item::Leave(a, b));
                            stack.push(Item::Len(x.len(), y.len()));
                            for (p, q) in x.iter().zip(y).rev() {
                                stack.push(Item::Pair(*p, *q));
                            }
                            Ordering::Equal
                        }
                        (Some(Obj::Ref(x)), Some(Obj::Ref(y))) => {
                            if !left.enter(a) || !right.enter(b) {
                                return Err(cyclic(op));
                            }
                            stack.push(Item::Leave(a, b));
                            stack.push(Item::Pair(*x, *y));
                            Ordering::Equal
                        }
                        // Alpha-equivalent code prints identically.
                        (Some(Obj::Code(x)), Some(Obj::Code(y))) => {
                            code::source(x, prog, budget)?.cmp(&code::source(y, prog, budget)?)
                        }
                        _ => {
                            return Err(Fault::internal(
                                "compare reached values it cannot compare",
                            ));
                        }
                    }
                }
            }
        };
        if o != Ordering::Equal {
            return Ok(o);
        }
    }
    Ok(Ordering::Equal)
}

/// FNV-1a over a tagged pre-order walk of the representation (never through canonical
/// functions), truncated to 63 bits.
pub fn hash(h: &Heap, prog: &Program, w: Word, budget: &mut Budget) -> Result<i64, Fault> {
    hash_in(&mut Raw { h, prog, budget }, w)
}

/// `hash`, a canonical constructor hashed as its canonical value.
pub(crate) fn hash_in<'p>(walk: &mut impl Walk<'p>, w: Word) -> Result<i64, Fault> {
    holding(walk, |walk, held| hash_walk(walk, w, held))
}

fn hash_walk<'p>(walk: &mut impl Walk<'p>, w: Word, held: &mut Held) -> Result<i64, Fault> {
    enum Item {
        Val(Word),
        /// A canonical value hashed: release it.
        Release,
        /// A Ref or Array hashed: off the path (no step).
        Leave(Word),
    }
    struct Fnv(u64);
    impl Fnv {
        fn bytes(&mut self, bs: &[u8]) {
            for b in bs {
                self.0 ^= *b as u64;
                self.0 = self.0.wrapping_mul(0x100000001b3);
            }
        }
        fn word(&mut self, x: u64) {
            self.bytes(&x.to_le_bytes());
        }
    }
    let mut f = Fnv(0xcbf29ce484222325);
    let mut path = OnPath::default();
    let mut stack = vec![Item::Val(w)];
    while let Some(item) = stack.pop() {
        let w = match item {
            Item::Val(w) => w,
            Item::Release => {
                release_last(walk, held, 1)?;
                continue;
            }
            Item::Leave(w) => {
                path.leave(w);
                continue;
            }
        };
        walk.budget().charge()?;
        if let Some((c, _)) = walk.canonical(w)? {
            held.push(c);
            stack.push(Item::Release);
            stack.push(Item::Val(c));
            continue;
        }
        let (h, prog, budget) = walk.parts();
        match w.decode() {
            Decoded::Int(n) => {
                f.word(1);
                f.word(n as u64);
            }
            Decoded::Char(c) => {
                f.word(2);
                f.word(c as u64);
            }
            Decoded::Bool(b) => {
                f.word(3);
                f.word(b as u64);
            }
            Decoded::Unit => f.word(4),
            Decoded::Ctor(id) => {
                f.word(5);
                f.word(id as u64);
                f.word(0);
            }
            Decoded::Ptr(_) => match h.get(w) {
                Some(Obj::Ctor { tag, fields }) => {
                    f.word(5);
                    f.word(*tag as u64);
                    f.word(fields.len() as u64);
                    stack.extend(fields.iter().rev().map(|x| Item::Val(*x)));
                }
                Some(Obj::Str(s)) => {
                    f.word(6);
                    f.word(s.len() as u64);
                    f.bytes(s.as_bytes());
                }
                Some(Obj::Bytes(bs)) => {
                    // Tag 11, not String's 6: `#x"61"` and `"a"` hash differently.
                    f.word(11);
                    f.word(bs.len() as u64);
                    f.bytes(bs);
                }
                Some(Obj::Float(x)) => {
                    f.word(7);
                    f.word(canon_float(*x).to_bits());
                }
                Some(Obj::Array(xs)) => {
                    if !path.enter(w) {
                        return Err(cyclic("hash"));
                    }
                    f.word(8);
                    f.word(xs.len() as u64);
                    stack.push(Item::Leave(w));
                    stack.extend(xs.iter().rev().map(|x| Item::Val(*x)));
                }
                Some(Obj::Ref(x)) => {
                    if !path.enter(w) {
                        return Err(cyclic("hash"));
                    }
                    f.word(9);
                    stack.push(Item::Leave(w));
                    stack.push(Item::Val(*x));
                }
                Some(Obj::Code(t)) => {
                    let s = code::source(t, prog, budget)?;
                    f.word(10);
                    f.word(s.len() as u64);
                    f.bytes(s.as_bytes());
                }
                _ => return Err(Fault::internal("hash reached a value it cannot hash")),
            },
        }
    }
    Ok(((f.0 << 1) as i64) >> 1)
}

/// How `show` prints a float: canonical syntax, `#nan`, `#inf` or `#-inf` included.
pub fn float_text(x: f64) -> String {
    alang_syntax::format_float(x)
}

/// The representation of a value, in alang syntax (never through canonical functions);
/// closures print as `<function>`.
pub fn show(h: &Heap, prog: &Program, w: Word, budget: &mut Budget) -> Result<String, Fault> {
    show_in(&mut Raw { h, prog, budget }, w, None)
}

/// `show`, cut to at most `max_bytes` bytes (at a char boundary) and then `…`. What the
/// debugger shows of locals and returned values in paused frames, so no code runs inside
/// them (L1 A7, Q2).
pub fn show_raw(
    h: &Heap,
    prog: &Program,
    w: Word,
    max_bytes: usize,
    budget: &mut Budget,
) -> Result<String, Fault> {
    show_in(&mut Raw { h, prog, budget }, w, Some(max_bytes))
}

/// Whether `out` is past `max`; if so, cuts it there and appends `…`.
fn cut(out: &mut String, max: Option<usize>) -> bool {
    let Some(max) = max.filter(|m| out.len() > *m) else {
        return false;
    };
    let mut end = max;
    while !out.is_char_boundary(end) {
        end -= 1;
    }
    out.truncate(end);
    out.push('…');
    true
}

/// `show` (cut at `max_bytes`), a canonical constructor printed as `(f c)`, f its type's
/// generate-via name and c its canonical value, or as `c` without one (A7).
pub(crate) fn show_in<'p>(
    walk: &mut impl Walk<'p>,
    w: Word,
    max_bytes: Option<usize>,
) -> Result<String, Fault> {
    holding(walk, |walk, held| show_walk(walk, w, max_bytes, held))
}

fn show_walk<'p>(
    walk: &mut impl Walk<'p>,
    w: Word,
    max_bytes: Option<usize>,
    held: &mut Held,
) -> Result<String, Fault> {
    enum Item<'p> {
        Val(Word),
        Text(&'p str),
        /// A canonical value printed: release it.
        Release,
        /// A Ref or Array printed: off the path (no step).
        Leave(Word),
    }
    /// Pushes ` item` for each item, then `close`, so they print in order.
    fn open<'p>(stack: &mut Vec<Item<'p>>, items: &[Word], close: &'static str) {
        stack.push(Item::Text(close));
        for w in items.iter().rev() {
            stack.push(Item::Val(*w));
            stack.push(Item::Text(" "));
        }
    }
    let prog: &'p Program = walk.parts().1;
    let name = |id: u32| -> Result<&'p str, Fault> {
        prog.ctors
            .get(id as usize)
            .map(|c| c.name.as_str())
            .ok_or_else(|| Fault::internal(format!("unknown constructor {id}")))
    };
    let mut out = String::new();
    let mut path = OnPath::default();
    let mut stack = vec![Item::Val(w)];
    while let Some(item) = stack.pop() {
        if cut(&mut out, max_bytes) {
            return Ok(out);
        }
        let w = match item {
            Item::Release => {
                release_last(walk, held, 1)?;
                continue;
            }
            Item::Leave(w) => {
                path.leave(w);
                continue;
            }
            Item::Text(t) => {
                walk.budget().charge()?;
                out.push_str(t);
                continue;
            }
            Item::Val(w) => {
                walk.budget().charge()?;
                w
            }
        };
        if let Some((c, via)) = walk.canonical(w)? {
            held.push(c);
            match via {
                Some(f) => {
                    out.push('(');
                    stack.push(Item::Text(")"));
                    stack.push(Item::Release);
                    stack.push(Item::Val(c));
                    stack.push(Item::Text(" "));
                    stack.push(Item::Text(f));
                }
                None => {
                    stack.push(Item::Release);
                    stack.push(Item::Val(c));
                }
            }
            continue;
        }
        let (h, _, budget) = walk.parts();
        match w.decode() {
            Decoded::Int(n) => out.push_str(&n.to_string()),
            Decoded::Char(c) => out.push_str(&Sexpr::Char(c).to_string()),
            Decoded::Bool(b) => out.push_str(if b { "true" } else { "false" }),
            Decoded::Unit => out.push_str("unit"),
            Decoded::Ctor(id) => {
                out.push('(');
                out.push_str(name(id)?);
                out.push(')');
            }
            Decoded::Ptr(_) => match h.get(w) {
                Some(Obj::Ctor { tag, fields }) => {
                    out.push('(');
                    out.push_str(name(*tag)?);
                    open(&mut stack, fields, ")");
                }
                Some(Obj::Str(s)) => out.push_str(&Sexpr::Str(s.clone()).to_string()),
                Some(Obj::Bytes(bs)) => out.push_str(&alang_syntax::bytes_text(bs)),
                Some(Obj::Float(x)) => out.push_str(&float_text(*x)),
                Some(Obj::Array(xs)) => {
                    if !path.enter(w) {
                        out.push_str("<cycle>");
                        continue;
                    }
                    out.push_str("(array");
                    stack.push(Item::Leave(w));
                    open(&mut stack, xs, ")");
                }
                Some(Obj::Ref(x)) => {
                    if !path.enter(w) {
                        out.push_str("<cycle>");
                        continue;
                    }
                    out.push_str("(ref");
                    stack.push(Item::Leave(w));
                    open(&mut stack, &[*x], ")");
                }
                // A continuation is a function value too, as natively (runtime.c `<function>`).
                Some(Obj::Closure { .. } | Obj::Cont(_)) => out.push_str("<function>"),
                Some(Obj::Task { .. }) => out.push_str("<task>"),
                Some(Obj::Scope(_)) => out.push_str("<scope>"),
                Some(Obj::Chan(_)) => out.push_str("<chan>"),
                Some(Obj::Mutex(_)) => out.push_str("<mutex>"),
                // The addresses cached when the socket was made (N4 plan A2).
                Some(Obj::Conn(id)) => match h.sock(*id) {
                    Some(Sock {
                        local,
                        peer: Some(peer),
                        ..
                    }) => out.push_str(&format!(
                        "<conn {} -> {}>",
                        net::addr_text(*local),
                        net::addr_text(*peer)
                    )),
                    Some(_) => return Err(Fault::internal("show reached a Conn without a peer")),
                    None => return Err(Fault::internal("show reached a freed socket")),
                },
                Some(Obj::TlsConn(id)) => match h.sock(*id) {
                    Some(Sock {
                        local,
                        peer: Some(peer),
                        sni,
                        ..
                    }) => out.push_str(&format!(
                        "<tls {} -> {} ({sni})>",
                        net::addr_text(*local),
                        net::addr_text(*peer)
                    )),
                    Some(_) => {
                        return Err(Fault::internal("show reached a TlsConn without a peer"));
                    }
                    None => return Err(Fault::internal("show reached a freed socket")),
                },
                Some(Obj::Listener(id)) => match h.sock(*id) {
                    Some(s) => out.push_str(&format!("<listener {}>", net::addr_text(s.local))),
                    None => return Err(Fault::internal("show reached a freed socket")),
                },
                Some(Obj::Code(t)) => {
                    out.push_str("(quote ");
                    out.push_str(&code::source(t, prog, budget)?);
                    out.push(')');
                }
                None => return Err(Fault::internal("show reached a dangling pointer")),
            },
        }
    }
    cut(&mut out, max_bytes);
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Config;
    use alang_lower::CtorInfo;
    use alang_store::Hash;
    use std::cmp::Ordering;

    fn prog() -> Program {
        let ty = (Hash([0; 32]), 0);
        let ctors = vec![
            CtorInfo {
                ty,
                name: "Nil".into(),
                arity: 0,
            },
            CtorInfo {
                ty,
                name: "Cons".into(),
                arity: 2,
            },
        ];
        Program {
            ctors,
            prelude: vec![],
            funs: vec![],
            globals: vec![],
            code_refs: vec![],
            entry: 0,
            members: Default::default(),
            effects: vec![],
            applies: Default::default(),
            canon: vec![],
            ctor_canon: vec![],
            applied: Default::default(),
        }
    }

    fn list(h: &mut Heap, xs: &[i64]) -> Word {
        let mut l = Word::ctor(0);
        for x in xs.iter().rev() {
            l = h.alloc(Obj::Ctor {
                tag: 1,
                fields: vec![Word::int(*x), l],
            });
        }
        l
    }

    fn budget() -> Budget {
        Budget::new(&Config::default())
    }

    #[test]
    fn show_prints_canonical_syntax() {
        let mut h = Heap::new();
        let l = list(&mut h, &[1, -2]);
        assert_eq!(
            show(&h, &prog(), l, &mut budget()).unwrap(),
            "(Cons 1 (Cons -2 (Nil)))"
        );
        let s = h.alloc(Obj::Str("a\"b\n".into()));
        let f = h.alloc(Obj::Float(2.0));
        let a = h.alloc(Obj::Array(vec![
            s,
            f,
            Word::char(' '),
            Word::bool(false),
            Word::UNIT,
        ]));
        assert_eq!(
            show(&h, &prog(), a, &mut budget()).unwrap(),
            r#"(array "a\"b\n" 2.0 #\space false unit)"#
        );
        let r = h.alloc(Obj::Ref(Word::int(5)));
        assert_eq!(show(&h, &prog(), r, &mut budget()).unwrap(), "(ref 5)");
        let e = h.alloc(Obj::Array(vec![]));
        assert_eq!(show(&h, &prog(), e, &mut budget()).unwrap(), "(array)");
        let c = h.alloc(Obj::Closure {
            fun: 0,
            captured: vec![],
        });
        assert_eq!(show(&h, &prog(), c, &mut budget()).unwrap(), "<function>");
        let k = h.alloc(Obj::Cont(0));
        assert_eq!(show(&h, &prog(), k, &mut budget()).unwrap(), "<function>");
        let inf = h.alloc(Obj::Float(f64::INFINITY));
        assert_eq!(show(&h, &prog(), inf, &mut budget()).unwrap(), "#inf");
    }

    #[test]
    fn show_prints_concurrency_objects_opaquely() {
        let mut h = Heap::new();
        let t = h.alloc(Obj::Task {
            id: 1,
            result: None,
        });
        let sc = h.alloc(Obj::Scope(0));
        let c = h.alloc(Obj::Chan(Box::new(crate::Chan {
            cap: 0,
            buf: Default::default(),
            closed: false,
            receivers: vec![],
        })));
        let m = h.alloc(Obj::Mutex(Word::int(0)));
        for (w, text) in [
            (t, "<task>"),
            (sc, "<scope>"),
            (c, "<chan>"),
            (m, "<mutex>"),
        ] {
            assert_eq!(show(&h, &prog(), w, &mut budget()).unwrap(), text);
        }
    }

    #[test]
    fn show_prints_sockets_by_their_cached_addresses() {
        let mut h = Heap::new();
        let local = "127.0.0.1:80".parse().unwrap();
        let peer = "[::1]:9".parse().unwrap();
        let ids = [
            h.add_sock(crate::Sock::plain(None, local, Some(peer))),
            h.add_sock(crate::Sock::plain(None, local, None)),
        ];
        let c = h.alloc(Obj::Conn(ids[0]));
        let l = h.alloc(Obj::Listener(ids[1]));
        let text = |w| show(&h, &prog(), w, &mut budget()).unwrap();
        assert_eq!(text(c), "<conn 127.0.0.1:80 -> [::1]:9>");
        assert_eq!(text(l), "<listener 127.0.0.1:80>");
        assert!(eq(&h, &prog(), c, l, &mut budget()).is_err());
        assert!(compare(&h, &prog(), l, c, &mut budget()).is_err());
        // A Conn always has a peer (ConnAddrs says the same).
        let lone = h.add_sock(crate::Sock::plain(None, local, None));
        let bad = h.alloc(Obj::Conn(lone));
        assert_eq!(
            show(&h, &prog(), bad, &mut budget()).unwrap_err().code,
            "internal"
        );
        assert!(hash(&h, &prog(), c, &mut budget()).is_err());
        // A TlsConn prints its addresses and server name, and is opaque like a Conn.
        let mut ts = crate::Sock::plain(None, local, Some(peer));
        ts.sni = "example.org".into();
        let tid = h.add_sock(ts);
        let t = h.alloc(Obj::TlsConn(tid));
        assert_eq!(
            show(&h, &prog(), t, &mut budget()).unwrap(),
            "<tls 127.0.0.1:80 -> [::1]:9 (example.org)>"
        );
        assert_eq!(
            eq(&h, &prog(), t, c, &mut budget()).unwrap_err().code,
            "internal"
        );
        assert_eq!(
            compare(&h, &prog(), c, t, &mut budget()).unwrap_err().code,
            "internal"
        );
        assert_eq!(
            hash(&h, &prog(), t, &mut budget()).unwrap_err().code,
            "internal"
        );
    }

    #[test]
    fn compare_orders_structurally() {
        let mut h = Heap::new();
        let a = list(&mut h, &[1, 2]);
        let b = list(&mut h, &[1, 2]);
        let c = list(&mut h, &[1, 3]);
        assert_eq!(
            compare(&h, &prog(), a, b, &mut budget()).unwrap(),
            Ordering::Equal
        );
        assert_eq!(
            compare(&h, &prog(), a, c, &mut budget()).unwrap(),
            Ordering::Less
        );
        assert_eq!(
            compare(&h, &prog(), Word::ctor(0), a, &mut budget()).unwrap(),
            Ordering::Less
        );
        let s1 = h.alloc(Obj::Str("abc".into()));
        let s2 = h.alloc(Obj::Str("abd".into()));
        assert_eq!(
            compare(&h, &prog(), s2, s1, &mut budget()).unwrap(),
            Ordering::Greater
        );
        let x = h.alloc(Obj::Array(vec![Word::int(5)]));
        let y = h.alloc(Obj::Array(vec![Word::int(5), Word::int(0)]));
        assert_eq!(
            compare(&h, &prog(), x, y, &mut budget()).unwrap(),
            Ordering::Less
        );
        let z = h.alloc(Obj::Float(0.0));
        let nz = h.alloc(Obj::Float(-0.0));
        assert!(!eq(&h, &prog(), z, nz, &mut budget()).unwrap());
        assert!(eq(&h, &prog(), a, b, &mut budget()).unwrap());
    }

    /// A23: NaNs of any sign or payload are one value to `eq`, `compare` and `hash`, after `inf`.
    #[test]
    fn every_nan_is_one_value() {
        let mut h = Heap::new();
        let mut b = budget();
        let nan = h.alloc(Obj::Float(f64::NAN));
        let neg = h.alloc(Obj::Float(-f64::NAN));
        let payload = h.alloc(Obj::Float(f64::from_bits(0x7FF0_0000_0000_0001)));
        let neg_payload = h.alloc(Obj::Float(f64::from_bits(0xFFF8_0000_0000_BEEF)));
        let inf = h.alloc(Obj::Float(f64::INFINITY));
        for w in [neg, payload, neg_payload] {
            assert!(eq(&h, &prog(), nan, w, &mut b).unwrap());
            assert_eq!(
                compare(&h, &prog(), w, nan, &mut b).unwrap(),
                Ordering::Equal
            );
            assert_eq!(
                compare(&h, &prog(), inf, w, &mut b).unwrap(),
                Ordering::Less
            );
            assert_eq!(
                hash(&h, &prog(), w, &mut b).unwrap(),
                hash(&h, &prog(), nan, &mut b).unwrap()
            );
            assert_eq!(show(&h, &prog(), w, &mut b).unwrap(), "#nan");
        }
    }

    #[test]
    fn bytes_compare_hash_and_show() {
        use Ordering::*;
        let mut h = Heap::new();
        let prog = prog();
        let mut b = budget();
        let mk = |h: &mut Heap, xs: &[u8]| h.alloc(Obj::Bytes(xs.to_vec()));
        let e = mk(&mut h, &[]);
        let a = mk(&mut h, &[0x01]);
        let a2 = mk(&mut h, &[0x01]);
        let ab = mk(&mut h, &[0x01, 0x00]);
        let hi = mk(&mut h, &[0xff]);
        let s = h.alloc(Obj::Str("a".into()));
        let x61 = mk(&mut h, &[0x61]);
        assert_eq!(compare(&h, &prog, e, a, &mut b).unwrap(), Less);
        assert_eq!(compare(&h, &prog, a, ab, &mut b).unwrap(), Less); // a proper prefix first
        assert_eq!(compare(&h, &prog, ab, hi, &mut b).unwrap(), Less); // unsigned: 0xff is high
        assert_eq!(compare(&h, &prog, hi, ab, &mut b).unwrap(), Greater);
        assert!(eq(&h, &prog, a, a2, &mut b).unwrap());
        assert!(!eq(&h, &prog, a, ab, &mut b).unwrap());
        assert_eq!(
            hash(&h, &prog, a, &mut b).unwrap(),
            hash(&h, &prog, a2, &mut b).unwrap()
        );
        assert_ne!(
            hash(&h, &prog, x61, &mut b).unwrap(),
            hash(&h, &prog, s, &mut b).unwrap()
        );
        assert_eq!(show(&h, &prog, ab, &mut b).unwrap(), "#x\"0100\"");
        assert_eq!(show(&h, &prog, e, &mut b).unwrap(), "#x\"\"");
    }

    #[test]
    fn equal_values_hash_equally() {
        let mut h = Heap::new();
        let a = list(&mut h, &[1, 2]);
        let b = list(&mut h, &[1, 2]);
        let c = list(&mut h, &[2, 1]);
        assert_eq!(
            hash(&h, &prog(), a, &mut budget()).unwrap(),
            hash(&h, &prog(), b, &mut budget()).unwrap()
        );
        assert_ne!(
            hash(&h, &prog(), a, &mut budget()).unwrap(),
            hash(&h, &prog(), c, &mut budget()).unwrap()
        );
    }

    #[test]
    fn deep_values_do_not_overflow_the_stack() {
        let mut h = Heap::new();
        let xs: Vec<i64> = (0..200_000).collect();
        let a = list(&mut h, &xs);
        let b = list(&mut h, &xs);
        let mut big = Budget::new(&Config {
            max_steps: u64::MAX,
            ..Config::default()
        });
        assert!(eq(&h, &prog(), a, b, &mut big).unwrap());
        assert!(show(&h, &prog(), a, &mut big).unwrap().len() > 200_000);
    }

    #[test]
    fn walks_charge_the_budget() {
        let mut h = Heap::new();
        let xs: Vec<i64> = (0..10_000).collect();
        let l = list(&mut h, &xs);
        let mut small = Budget::new(&Config {
            max_steps: 1000,
            ..Config::default()
        });
        assert_eq!(
            show(&h, &prog(), l, &mut small).unwrap_err().code,
            "eval.budget_exceeded"
        );
    }

    /// A Ref holding a constructor that holds the Ref: r → (Cons 1 r).
    fn cyclic_ref(h: &mut Heap) -> Word {
        let r = h.alloc(Obj::Ref(Word::UNIT));
        let c = h.alloc(Obj::Ctor {
            tag: 1,
            fields: vec![Word::int(1), r],
        });
        if let Some(Obj::Ref(x)) = h.get_mut(r) {
            *x = c;
        }
        r
    }

    #[test]
    fn show_prints_a_cycle_once() {
        let mut h = Heap::new();
        let r = cyclic_ref(&mut h);
        assert_eq!(
            show(&h, &prog(), r, &mut budget()).unwrap(),
            "(ref (Cons 1 <cycle>))"
        );
        let a = h.alloc(Obj::Array(vec![Word::UNIT]));
        if let Some(Obj::Array(xs)) = h.get_mut(a) {
            xs[0] = a;
        }
        assert_eq!(
            show(&h, &prog(), a, &mut budget()).unwrap(),
            "(array <cycle>)"
        );
    }

    #[test]
    fn shared_is_not_cyclic() {
        let mut h = Heap::new();
        let inner = h.alloc(Obj::Array(vec![Word::int(7)]));
        let outer = h.alloc(Obj::Array(vec![inner, inner]));
        assert_eq!(
            show(&h, &prog(), outer, &mut budget()).unwrap(),
            "(array (array 7) (array 7))"
        );
        let other = h.alloc(Obj::Array(vec![inner, inner]));
        assert!(eq(&h, &prog(), outer, other, &mut budget()).unwrap());
        hash(&h, &prog(), outer, &mut budget()).unwrap();
    }

    /// Paths deeper than `PATH_SCAN`, where membership is the set: a chain of 40 Refs shared
    /// three times side by side is no cycle, and closing the chain into a ring makes one.
    #[test]
    fn deep_paths_leave_and_meet_cycles() {
        let mut h = Heap::new();
        let mut refs = vec![h.alloc(Obj::Ref(Word::int(0)))];
        for _ in 1..40 {
            let r = h.alloc(Obj::Ref(*refs.last().unwrap()));
            refs.push(r);
        }
        let top = *refs.last().unwrap();
        let a = h.alloc(Obj::Array(vec![top, top, top]));
        let b = h.alloc(Obj::Array(vec![top, top, top]));
        let chain = format!("{}0{}", "(ref ".repeat(40), ")".repeat(40));
        assert_eq!(
            show(&h, &prog(), a, &mut budget()).unwrap(),
            format!("(array {chain} {chain} {chain})")
        );
        assert!(eq(&h, &prog(), a, b, &mut budget()).unwrap());
        hash(&h, &prog(), a, &mut budget()).unwrap();
        if let Some(Obj::Ref(x)) = h.get_mut(refs[0]) {
            *x = top;
        }
        let shown = show(&h, &prog(), top, &mut budget()).unwrap();
        assert_eq!(
            shown,
            format!("{}<cycle>{}", "(ref ".repeat(40), ")".repeat(40))
        );
        assert_eq!(
            hash(&h, &prog(), a, &mut budget()).unwrap_err().code,
            "eval.cyclic_value"
        );
    }

    #[test]
    fn eq_compare_and_hash_fault_on_a_cycle() {
        let mut h = Heap::new();
        let (a, b) = (cyclic_ref(&mut h), cyclic_ref(&mut h));
        let e = eq(&h, &prog(), a, b, &mut budget()).unwrap_err();
        assert_eq!(e.code, "eval.cyclic_value");
        assert_eq!(
            e.message,
            "`eq` reached a cyclic value: a Ref or Array that contains itself"
        );
        let e = compare(&h, &prog(), a, b, &mut budget()).unwrap_err();
        assert_eq!(
            e.message,
            "`compare` reached a cyclic value: a Ref or Array that contains itself"
        );
        let e = hash(&h, &prog(), a, &mut budget()).unwrap_err();
        assert_eq!(e.code, "eval.cyclic_value");
        assert_eq!(
            e.message,
            "`hash` reached a cyclic value: a Ref or Array that contains itself"
        );
        // The same value: equal by identity, no fault (Q5).
        assert!(eq(&h, &prog(), a, a, &mut budget()).unwrap());
    }

    #[test]
    fn eq_compare_and_hash_fault_on_an_array_cycle() {
        let mut h = Heap::new();
        let cyclic_array = |h: &mut Heap| {
            let a = h.alloc(Obj::Array(vec![Word::int(1), Word::UNIT]));
            if let Some(Obj::Array(xs)) = h.get_mut(a) {
                xs[1] = a;
            }
            a
        };
        let (a, b) = (cyclic_array(&mut h), cyclic_array(&mut h));
        let message = |op: &str| {
            format!("`{op}` reached a cyclic value: a Ref or Array that contains itself")
        };
        let e = eq(&h, &prog(), a, b, &mut budget()).unwrap_err();
        assert_eq!((e.code, e.message), ("eval.cyclic_value", message("eq")));
        let e = compare(&h, &prog(), a, b, &mut budget()).unwrap_err();
        assert_eq!(
            (e.code, e.message),
            ("eval.cyclic_value", message("compare"))
        );
        let e = hash(&h, &prog(), a, &mut budget()).unwrap_err();
        assert_eq!((e.code, e.message), ("eval.cyclic_value", message("hash")));
        assert!(eq(&h, &prog(), a, a, &mut budget()).unwrap());
    }

    /// Leave markers charge nothing: a walk over Refs and Arrays costs what it did.
    #[test]
    fn leave_markers_are_free() {
        let mut h = Heap::new();
        let inner = h.alloc(Obj::Array(vec![Word::int(7)]));
        let r = h.alloc(Obj::Ref(inner));
        let other_inner = h.alloc(Obj::Array(vec![Word::int(7)]));
        let other = h.alloc(Obj::Ref(other_inner));
        let steps = |f: &dyn Fn(&mut Budget)| {
            let mut b = budget();
            f(&mut b);
            b.saved().0
        };
        // eq: pair(r) + pair(inner) + pair(7) + len = 4.
        assert_eq!(
            steps(&|b| assert!(eq(&h, &prog(), r, other, b).unwrap())),
            4
        );
        // hash: r, inner, 7 = 3.
        assert_eq!(
            steps(&|b| {
                hash(&h, &prog(), r, b).unwrap();
            }),
            3
        );
        // show: r, " ", inner, " ", 7, ")", ")" = 7.
        assert_eq!(
            steps(&|b| {
                show(&h, &prog(), r, b).unwrap();
            }),
            7
        );
    }
}
