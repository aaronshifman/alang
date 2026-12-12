//! The explicit heap: reference-counted objects (the ownership contract is in `alang_lower::ir`).

use std::collections::VecDeque;
use std::sync::Arc;

use crate::budget::Fault;
use crate::code::Code;
use crate::value::{Decoded, Word};

/// A channel (spec §3.4). It owns a reference to each buffered value.
#[derive(Debug, Clone, PartialEq)]
pub struct Chan {
    pub cap: usize,
    pub buf: VecDeque<Word>,
    pub closed: bool,
    /// Tasks parked in `recv` on this channel. A send may hand a value to one of them even when
    /// the buffer is full (C2 plan, R7). Only the count matters, not the order.
    pub receivers: Vec<u32>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Obj {
    Ctor {
        tag: u32,
        fields: Vec<Word>,
    },
    Str(String),
    /// An immutable byte string (B1): a leaf, like `Str`.
    Bytes(Vec<u8>),
    Float(f64),
    Array(Vec<Word>),
    Ref(Word),
    Closure {
        fun: u32,
        captured: Vec<Word>,
    },
    /// Quoted code: a leaf for reference counting (`Arc` shares its subterms).
    Code(Arc<Code>),
    /// A task handle. `result` holds the task's value once it returned normally.
    Task {
        id: u32,
        result: Option<Word>,
    },
    /// A scope: the machine's group id.
    Scope(u32),
    Chan(Box<Chan>),
    /// A mutex and its contents.
    Mutex(Word),
    /// A continuation: the machine's slot id (`Machine.conts`, V7 H28). Its segment's frames
    /// are machine state, like a task's frames, so it has no children. It is never sendable.
    Cont(u32),
    /// A connection: its entry in `Heap.socks` (N4 plan A17). Freeing the object closes it.
    Conn(u32),
    /// A listener: its entry in `Heap.socks`.
    Listener(u32),
    /// A TLS connection: its entry in `Heap.socks`, whose `tls` is set (N6 plan A12). Freeing the
    /// object closes it.
    TlsConn(u32),
}

/// An open (or closed) socket the heap owns (N4 plan A17). Dropping it closes the descriptor.
pub struct Sock {
    /// `None` once closed (`tcp-close`, `listener-close`).
    pub socket: Option<socket2::Socket>,
    /// The addresses, cached when the socket is made, so a closed socket prints the same. A
    /// Conn has a peer; a Listener has none.
    pub local: std::net::SocketAddr,
    pub peer: Option<std::net::SocketAddr>,
    /// The task whose `tcp-write` holds the write slot, from the write's start until it
    /// returns or is cancelled (plan A14, refined at Task 13): any other writer is Busy.
    pub writer: Option<u32>,
    /// A TlsConn's TLS state (N6 plan A12); `None` for a Conn or a Listener.
    pub tls: Option<Box<alang_tls::Client>>,
    /// The server name a TlsConn was made for (`show` prints it); empty otherwise.
    pub sni: String,
}

impl std::fmt::Debug for Sock {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Sock")
            .field("socket", &self.socket)
            .field("local", &self.local)
            .field("peer", &self.peer)
            .field("writer", &self.writer)
            .field("tls", &self.tls.is_some())
            .field("sni", &self.sni)
            .finish()
    }
}

impl Sock {
    /// The entry of a connect in progress (plan A15, A19): no object refers to it, so its
    /// addresses are never read. `local` is the placeholder `0.0.0.0:0` and `peer` is `None`
    /// until the connect succeeds and both are set, before its `Obj::Conn` is made.
    pub fn connecting(socket: socket2::Socket) -> Sock {
        Sock::plain(
            Some(socket),
            std::net::SocketAddr::from(([0, 0, 0, 0], 0)),
            None,
        )
    }

    /// A Conn's (`peer` set) or a Listener's (`peer` `None`) entry: no writer, no TLS state.
    pub fn plain(
        socket: Option<socket2::Socket>,
        local: std::net::SocketAddr,
        peer: Option<std::net::SocketAddr>,
    ) -> Sock {
        Sock {
            socket,
            local,
            peer,
            writer: None,
            tls: None,
            sni: String::new(),
        }
    }
}

/// A TLS entry dropped with the heap (the eval's end) still sends its close_notify (N6 plan
/// A7; `Sock::shut_tls`, in tls.rs); `Heap::close_sock` has already done so for one closed
/// before.
impl Drop for Sock {
    fn drop(&mut self) {
        self.shut_tls();
    }
}

#[derive(Debug)]
struct Slot {
    count: u32,
    /// Whether a Ref or Array is reachable from the object, fixed when it is allocated: its
    /// children never change except inside a Ref or Array, which have the bit anyway, or a Chan,
    /// Mutex or Task, whose incoming values are checked at the task boundary instead (§4.3).
    mutable: bool,
    obj: Obj,
}

#[derive(Debug, Default)]
pub struct Heap {
    /// `None` is a freed slot.
    objs: Vec<Option<Slot>>,
    free: Vec<usize>,
    live: usize,
    /// The approximate size of the live objects, in words (see [`Obj::words`]).
    words: usize,
    /// Never reuse a freed slot (tests; a debugger's sub-run).
    no_reuse: bool,
    /// The free slots set aside while `no_reuse` is on (`set_no_reuse`), and those freed
    /// meanwhile: they are reused again once it is off.
    set_aside: Vec<usize>,
    /// Whether `no_reuse` was turned on by `set_no_reuse` over a reusing heap (a debugger's
    /// sub-run), so freed slots are kept for later. A heap made with `with_no_reuse` keeps
    /// none: it never reuses a slot.
    reclaim: bool,
    /// The ids of continuations freed since the machine last routed them to their owners
    /// (V7 H29): dropping one unwinds its segment later, at a drop point of its task.
    pub(crate) dropped: Vec<u32>,
    /// The sockets the run owns, indexed by `Obj::Conn`/`Obj::Listener`/`Obj::TlsConn` (`None`
    /// is a free entry). Dropping the heap closes every one.
    socks: Vec<Option<Sock>>,
    /// Freed entries, reused like `free` (and set aside like it while `no_reuse` is on).
    free_socks: Vec<u32>,
    set_aside_socks: Vec<u32>,
    /// The entries holding an open socket.
    open: usize,
}

impl Obj {
    /// This object's approximate size in words: a header, plus its fields or elements, or its
    /// bytes / 8 for a string or byte string.
    pub fn words(&self) -> usize {
        1 + match self {
            Obj::Ctor { fields: ws, .. } | Obj::Array(ws) | Obj::Closure { captured: ws, .. } => {
                ws.len()
            }
            Obj::Str(s) => s.len().div_ceil(8),
            Obj::Bytes(b) => b.len().div_ceil(8),
            Obj::Float(_) | Obj::Ref(_) | Obj::Task { .. } | Obj::Mutex(_) => 1,
            Obj::Code(_) => 3,
            Obj::Scope(_) | Obj::Cont(_) => 0,
            Obj::Conn(_) | Obj::Listener(_) | Obj::TlsConn(_) => 1,
            Obj::Chan(_) => 3,
        }
    }

    /// Pushes the words this object holds references to.
    fn children(&self, out: &mut Vec<Word>) {
        match self {
            Obj::Ctor { fields: ws, .. } | Obj::Array(ws) | Obj::Closure { captured: ws, .. } => {
                out.extend_from_slice(ws)
            }
            Obj::Ref(w) | Obj::Mutex(w) => out.push(*w),
            Obj::Task { result, .. } => out.extend(result.iter().copied()),
            Obj::Chan(c) => out.extend(c.buf.iter().copied()),
            Obj::Str(_)
            | Obj::Bytes(_)
            | Obj::Float(_)
            | Obj::Code(_)
            | Obj::Scope(_)
            | Obj::Cont(_)
            | Obj::Conn(_)
            | Obj::Listener(_)
            | Obj::TlsConn(_) => {}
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

    /// Turns slot reuse off (or back on), returning the old setting. A debugger's sub-run turns
    /// it off so that every object it makes is above the `watermark`: the slots already free
    /// are set aside (nothing is freed into the free list while it is off) and come back when
    /// reuse is turned on again.
    pub fn set_no_reuse(&mut self, on: bool) -> bool {
        if on && !self.no_reuse {
            self.set_aside.append(&mut self.free);
            self.set_aside_socks.append(&mut self.free_socks);
            self.reclaim = true;
        } else if !on {
            self.free.append(&mut self.set_aside);
            self.free_socks.append(&mut self.set_aside_socks);
            self.reclaim = false;
        }
        std::mem::replace(&mut self.no_reuse, on)
    }

    /// The number of slots ever handed out: with reuse off, every object made from now on has a
    /// slot at or above it.
    pub fn watermark(&self) -> usize {
        self.objs.len()
    }

    /// The slot `w` points to, or `None` for an immediate.
    pub fn slot(w: Word) -> Option<usize> {
        match w.decode() {
            Decoded::Ptr(i) => Some(i),
            _ => None,
        }
    }

    /// A new object holding one reference.
    pub fn alloc(&mut self, obj: Obj) -> Word {
        self.live += 1;
        self.words += obj.words();
        let mutable = match &obj {
            Obj::Ref(_) | Obj::Array(_) | Obj::Cont(_) => true,
            Obj::Ctor { fields: ws, .. } | Obj::Closure { captured: ws, .. } => {
                ws.iter().any(|w| self.mutable_reachable(*w))
            }
            _ => false,
        };
        let slot = Slot {
            count: 1,
            mutable,
            obj,
        };
        match self.free.pop() {
            Some(i) => {
                self.objs[i] = Some(slot);
                Word::ptr(i)
            }
            None => {
                self.objs.push(Some(slot));
                Word::ptr(self.objs.len() - 1)
            }
        }
    }

    pub fn get(&self, w: Word) -> Option<&Obj> {
        match w.decode() {
            Decoded::Ptr(i) => self.objs.get(i)?.as_ref().map(|s| &s.obj),
            _ => None,
        }
    }

    /// Object `w` and socket entry `id` at once (`tls-write` sends from a Bytes object
    /// without copying it).
    pub(crate) fn get_with_sock(&mut self, w: Word, id: u32) -> (Option<&Obj>, Option<&mut Sock>) {
        let o = match w.decode() {
            Decoded::Ptr(i) => self.objs.get(i).and_then(|s| s.as_ref()).map(|s| &s.obj),
            _ => None,
        };
        (o, self.socks.get_mut(id as usize).and_then(|s| s.as_mut()))
    }

    /// Only a Ref, Array, Chan, Mutex or Task may be changed in place: the mutable bit of a
    /// constructor or closure is fixed at allocation.
    pub fn get_mut(&mut self, w: Word) -> Option<&mut Obj> {
        match w.decode() {
            Decoded::Ptr(i) => self.objs.get_mut(i)?.as_mut().map(|s| &mut s.obj),
            _ => None,
        }
    }

    fn slot_mut(&mut self, w: Word) -> Result<Option<&mut Slot>, Fault> {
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
        if let Some(o) = self.slot_mut(w)? {
            o.count = o.count.saturating_add(n);
        }
        Ok(())
    }

    /// Test-only: sets an object's reference count.
    #[cfg(test)]
    fn set_count(&mut self, w: Word, n: u32) {
        self.slot_mut(w).unwrap().unwrap().count = n;
    }

    /// Drops a reference. Objects whose count reaches zero are freed, and so are their
    /// children in turn, iteratively.
    pub fn dec(&mut self, w: Word) -> Result<(), Fault> {
        let mut work = vec![w];
        while let Some(w) = work.pop() {
            let Some(o) = self.slot_mut(w)? else { continue };
            if o.count == u32::MAX {
                continue; // immortal
            }
            o.count -= 1;
            if o.count == 0 {
                let Decoded::Ptr(i) = w.decode() else {
                    unreachable!("slot() returned an object")
                };
                let obj = self.objs[i].take().expect("the slot was live").obj;
                if !self.no_reuse {
                    self.free.push(i);
                } else if self.reclaim {
                    self.set_aside.push(i);
                }
                self.live -= 1;
                self.words = self.words.saturating_sub(obj.words());
                match obj {
                    Obj::Cont(id) => self.dropped.push(id),
                    Obj::Conn(id) | Obj::Listener(id) | Obj::TlsConn(id) => self.drop_sock(id),
                    _ => {}
                }
                obj.children(&mut work);
            }
        }
        Ok(())
    }

    /// Whether a Ref or Array is reachable from `w` (false for immediates): the O(1) check a
    /// value must pass to cross a task boundary.
    pub fn mutable_reachable(&self, w: Word) -> bool {
        match w.decode() {
            Decoded::Ptr(i) => self
                .objs
                .get(i)
                .and_then(|s| s.as_ref())
                .is_some_and(|s| s.mutable),
            _ => false,
        }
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

    /// Takes an entry for `s`, which may be open. Its id indexes `Obj::Conn`, `Obj::Listener` or
    /// `Obj::TlsConn`.
    pub fn add_sock(&mut self, s: Sock) -> u32 {
        if s.socket.is_some() {
            self.open += 1;
        }
        match self.free_socks.pop() {
            Some(id) => {
                self.socks[id as usize] = Some(s);
                id
            }
            None => {
                self.socks.push(Some(s));
                (self.socks.len() - 1) as u32
            }
        }
    }

    pub fn sock(&self, id: u32) -> Option<&Sock> {
        self.socks.get(id as usize)?.as_ref()
    }

    pub fn sock_mut(&mut self, id: u32) -> Option<&mut Sock> {
        self.socks.get_mut(id as usize)?.as_mut()
    }

    /// Closes the socket (its descriptor), keeping the entry and its cached addresses. A second
    /// close does nothing. A TlsConn's close_notify goes first, as best it can (N6 plan A7;
    /// `Sock::shut_tls`, in tls.rs).
    pub fn close_sock(&mut self, id: u32) {
        if let Some(s) = self.sock_mut(id) {
            s.shut_tls();
            if s.socket.take().is_some() {
                self.open -= 1;
            }
        }
    }

    /// Moves the descriptor out of entry `id` (`tls-connect`, N6 plan A12), leaving the entry
    /// closed with its addresses; `add_sock` takes it back in as a TLS entry.
    pub(crate) fn take_socket(&mut self, id: u32) -> Option<socket2::Socket> {
        let s = self.sock_mut(id)?.socket.take();
        if s.is_some() {
            self.open -= 1;
        }
        s
    }

    /// Closes the socket and frees its entry. Like a heap slot, a freed entry is not handed
    /// out again while `no_reuse` is on.
    pub fn drop_sock(&mut self, id: u32) {
        self.close_sock(id);
        if let Some(e) = self.socks.get_mut(id as usize)
            && e.take().is_some()
        {
            if !self.no_reuse {
                self.free_socks.push(id);
            } else if self.reclaim {
                self.set_aside_socks.push(id);
            }
        }
    }

    /// The number of open sockets, counting a connect in progress (N4 plan A19).
    pub fn open_socks(&self) -> usize {
        self.open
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
    fn slots_set_aside_while_reuse_is_off_come_back() {
        let mut h = Heap::new();
        let a = h.alloc(Obj::Float(1.0));
        let _b = h.alloc(Obj::Float(2.0));
        h.dec(a).unwrap();
        assert!(!h.set_no_reuse(true));
        let mark = h.watermark();
        let c = h.alloc(Obj::Float(3.0));
        assert!(
            Heap::slot(c).unwrap() >= mark,
            "a freed old slot is not handed out"
        );
        h.dec(c).unwrap();
        let d = h.alloc(Obj::Float(4.0));
        assert!(Heap::slot(d).unwrap() > Heap::slot(c).unwrap());
        h.dec(d).unwrap();
        assert!(h.set_no_reuse(false));
        // The old free slot and both freed meanwhile are reused.
        let mut again: Vec<usize> = (0..3)
            .map(|i| Heap::slot(h.alloc(Obj::Float(i as f64))).unwrap())
            .collect();
        again.sort();
        let mut want = vec![
            Heap::slot(a).unwrap(),
            Heap::slot(c).unwrap(),
            Heap::slot(d).unwrap(),
        ];
        want.sort();
        assert_eq!(again, want);
        // A heap that never reuses keeps nothing.
        let mut n = Heap::with_no_reuse();
        let x = n.alloc(Obj::Float(1.0));
        n.dec(x).unwrap();
        assert!(n.set_no_reuse(true));
        assert!(n.set_no_reuse(true));
        assert!(n.set_aside.is_empty() && n.free.is_empty());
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
    fn bytes_are_immutable_leaves_sized_by_their_length() {
        let mut h = Heap::new();
        let e = h.alloc(Obj::Bytes(vec![]));
        assert_eq!(h.words(), 1);
        let b = h.alloc(Obj::Bytes(vec![0xff; 80]));
        assert_eq!(h.words(), 12);
        assert_eq!(Obj::Bytes(vec![0; 9]).words(), 3);
        // Not mutable, so sendable, alone and inside a constructor.
        assert!(!h.mutable_reachable(b));
        let c = h.alloc(Obj::Ctor {
            tag: 0,
            fields: vec![b, e],
        });
        assert!(!h.mutable_reachable(c));
        // A leaf: it holds no references, and freeing its parent frees it.
        let mut kids = Vec::new();
        Obj::Bytes(vec![1, 2, 3]).children(&mut kids);
        assert!(kids.is_empty());
        h.dec(c).unwrap();
        assert_eq!((h.live(), h.words()), (0, 0));
    }

    #[test]
    fn freeing_a_socket_object_closes_and_frees_its_entry() {
        let mut h = Heap::new();
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let local = l.local_addr().unwrap();
        let s = socket2::Socket::from(l);
        let id = h.add_sock(Sock::plain(Some(s), local, None));
        assert_eq!(h.open_socks(), 1);
        let w = h.alloc(Obj::Listener(id));
        assert!(!h.mutable_reachable(w), "sockets are sendable");
        h.close_sock(id);
        h.close_sock(id);
        assert_eq!(h.open_socks(), 0);
        assert_eq!(
            h.sock(id).unwrap().local,
            local,
            "a closed socket keeps its addresses"
        );
        h.dec(w).unwrap();
        assert!(h.sock(id).is_none());
        // Dropping an open socket's object closes it.
        let l = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let id2 = h.add_sock(Sock::plain(Some(socket2::Socket::from(l)), local, None));
        assert_eq!(id2, id, "the freed entry is reused");
        let w = h.alloc(Obj::Conn(id2));
        assert_eq!(h.open_socks(), 1);
        h.dec(w).unwrap();
        assert_eq!((h.open_socks(), h.live()), (0, 0));
        // With reuse off, a freed entry is not handed out again.
        let mut n = Heap::with_no_reuse();
        let a = n.add_sock(Sock::connecting(socket2::Socket::from(
            std::net::TcpListener::bind("127.0.0.1:0").unwrap(),
        )));
        n.drop_sock(a);
        assert_eq!(n.open_socks(), 0);
        let b = n.add_sock(Sock::plain(None, local, None));
        assert_ne!(a, b);
        assert!(n.sock(a).is_none());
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

    #[test]
    fn the_mutable_bit_is_fixed_at_allocation() {
        let mut h = Heap::new();
        let s = h.alloc(Obj::Str("x".into()));
        let r = h.alloc(Obj::Ref(Word::int(1)));
        let a = h.alloc(Obj::Array(vec![]));
        let pure = h.alloc(Obj::Ctor {
            tag: 0,
            fields: vec![s, Word::int(2)],
        });
        let holds_ref = h.alloc(Obj::Closure {
            fun: 0,
            captured: vec![r],
        });
        let deep = h.alloc(Obj::Ctor {
            tag: 1,
            fields: vec![holds_ref],
        });
        assert!(!h.mutable_reachable(Word::int(3)));
        assert!(!h.mutable_reachable(s));
        assert!(h.mutable_reachable(r));
        assert!(h.mutable_reachable(a));
        assert!(!h.mutable_reachable(pure));
        assert!(h.mutable_reachable(deep));
        let m = h.alloc(Obj::Mutex(Word::int(0)));
        assert!(!h.mutable_reachable(m), "a mutex is meant to be shared");
        let k = h.alloc(Obj::Cont(0));
        let holds_k = h.alloc(Obj::Ctor {
            tag: 0,
            fields: vec![k],
        });
        assert!(
            h.mutable_reachable(holds_k),
            "a continuation is never sendable"
        );
    }

    #[test]
    fn a_freed_continuation_is_queued_to_drop() {
        let mut h = Heap::new();
        let k = h.alloc(Obj::Cont(7));
        assert_eq!(h.words(), 1);
        h.inc(k).unwrap();
        h.dec(k).unwrap();
        assert!(h.dropped.is_empty());
        let c = h.alloc(Obj::Ctor {
            tag: 0,
            fields: vec![k],
        });
        h.dec(c).unwrap();
        assert_eq!(h.dropped, [7]);
        assert_eq!(h.live(), 0);
    }

    #[test]
    fn channel_buffers_and_task_results_are_children() {
        let mut h = Heap::new();
        let s = h.alloc(Obj::Str("in flight".into()));
        let c = h.alloc(Obj::Chan(Box::new(Chan {
            cap: 1,
            buf: [s].into(),
            closed: false,
            receivers: vec![],
        })));
        let v = h.alloc(Obj::Str("done".into()));
        let t = h.alloc(Obj::Task {
            id: 1,
            result: Some(v),
        });
        let m = h.alloc(Obj::Mutex(t));
        h.dec(c).unwrap();
        h.dec(m).unwrap();
        assert_eq!(h.live(), 0);
    }
}
