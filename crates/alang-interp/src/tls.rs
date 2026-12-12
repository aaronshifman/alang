//! The TLS builtins (N6): `alang_tls::Client` over N4's sockets. The client never does IO; these
//! arms move ciphertext between it and the socket, parking on `Key::Sock` as N4's builtins do, so
//! the poller, cancellation, the one-reader-one-writer rule and the socket count stay N4's.

use alang_lower::{PreludeCtor, Prim};
use alang_tls::{Client, Got, TlsFail};

use super::{Machine, PrimResult, again, eintr, freed_socket, park, recv, send};
use crate::budget::Fault;
use crate::heap::{Obj, Sock};
use crate::net::NetErr;
use crate::tasks::{Dir, Key};
use crate::value::Word;

/// The most ciphertext one `recv` takes: the largest TLS ciphertext record body,
/// 16384 + 2048 bytes.
const RECORD: usize = 18432;

/// The most plaintext one `tls-read` returns, whatever its n: one record's worth. It reads
/// into a scratch buffer this size and copies out what arrived, rather than zeroing n bytes
/// (up to 1 MiB) on every attempt. Returning less than n is allowed, as for `tcp-read`.
const SCRATCH: usize = 16384;

/// The text of the handshake failure at the transport's EOF (as `alang_tls` reports it).
const CLOSED_IN_HANDSHAKE: &str = "connection closed during the handshake";

/// Why a `tls-connect` failed: the prelude's TlsError.
enum ConnectErr {
    Net(NetErr),
    Tls(TlsFail),
}

/// Where a handshake got to.
enum Handshake {
    /// Waiting for the socket.
    Park(Dir),
    /// Done: the TlsConn can be handed out. A failure right after the handshake (in the same
    /// read as the server's Finished) is left for the first `tls-read` or `tls-write` (plan A6).
    Done,
    Failed(ConnectErr),
}

/// Sends what the socket takes of the client's ciphertext: `Ok(true)` once all of it is sent,
/// `Ok(false)` when the socket buffer is full.
fn flush(s: &socket2::Socket, c: &mut Client) -> Result<bool, NetErr> {
    loop {
        let r = {
            let out = c.outgoing();
            if out.is_empty() {
                return Ok(true);
            }
            eintr(|| send(s, out))
        };
        match r {
            Ok(0) => return Ok(false),
            Ok(k) => c.sent(k),
            Err(e) if again(&e) => return Ok(false),
            Err(e) => return Err(e.into()),
        }
    }
}

/// A failure after the handshake (plan A6): `(NetOther "tls: TEXT")`, every time.
fn after_handshake(c: &Client) -> NetErr {
    let text = c
        .failure()
        .map_or("the connection failed", TlsFail::late_text);
    NetErr::Other(format!("tls: {text}"))
}

impl Sock {
    /// A TLS entry's close (plan A7): queue close_notify and make one non-blocking attempt to
    /// send it. Nothing for a Conn or Listener, a closed socket, an unfinished handshake or a
    /// failed connection.
    pub(crate) fn shut_tls(&mut self) {
        if let (Some(s), Some(c)) = (self.socket.as_ref(), self.tls.as_deref_mut())
            && c.handshook()
            && c.failure().is_none()
        {
            c.close();
            let _ = flush(s, c);
        }
    }

    fn halves(&mut self) -> Option<(&socket2::Socket, &mut Client)> {
        Some((self.socket.as_ref()?, self.tls.as_deref_mut()?))
    }
}

/// Drives a handshake as far as the socket allows (plan A4, A12).
fn handshake(e: &mut Sock) -> Handshake {
    let Some((s, c)) = e.halves() else {
        return Handshake::Failed(ConnectErr::Net(NetErr::Closed));
    };
    loop {
        match flush(s, c) {
            Err(n) => return Handshake::Failed(ConnectErr::Net(n)),
            Ok(false) => return Handshake::Park(Dir::Write),
            Ok(true) => {}
        }
        if c.handshook() {
            return Handshake::Done;
        }
        match eintr(|| recv(s, RECORD)) {
            Err(e) if again(&e) => return Handshake::Park(Dir::Read),
            Err(e) => return Handshake::Failed(ConnectErr::Net(e.into())),
            // An empty read is the peer's EOF, which `feed` reports as a handshake failure.
            Ok(b) => {
                if let Err(f) = c.feed(&b) {
                    // The alert, if the socket takes it now; the connection is over either way.
                    let _ = flush(s, c);
                    if c.handshook() {
                        return Handshake::Done;
                    }
                    return Handshake::Failed(ConnectErr::Tls(f));
                }
                // A guard against spinning on EOF: should `feed` ever accept one mid-handshake,
                // every later `recv` would be empty too.
                if b.is_empty() && !c.handshook() {
                    return Handshake::Failed(ConnectErr::Tls(TlsFail::Handshake(
                        CLOSED_IN_HANDSHAKE.into(),
                    )));
                }
            }
        }
    }
}

/// `tls-read`'s loop (plan A6, A21): `None` parks for input. Ciphertext the client wants to send
/// (a key update's answer, say) goes out as far as the socket takes it, never parking.
fn read(e: &mut Sock, n: usize) -> Option<Result<Vec<u8>, NetErr>> {
    let Some((s, c)) = e.halves() else {
        return Some(Err(NetErr::Closed));
    };
    let mut buf = [0u8; SCRATCH];
    let buf = &mut buf[..n.min(SCRATCH)];
    // The transport's EOF was fed in this call.
    let mut eof = false;
    loop {
        match c.read(buf) {
            Got::Data(k) => {
                let _ = flush(s, c);
                return Some(Ok(buf[..k].to_vec()));
            }
            Got::CloseNotify => return Some(Ok(Vec::new())),
            Got::Truncated => return Some(Err(NetErr::Reset)),
            Got::Failed => {
                // The alert, if the socket takes it now.
                let _ = flush(s, c);
                return Some(Err(after_handshake(c)));
            }
            // A guard against spinning: after the EOF the client must have an answer.
            Got::Again if eof => return Some(Err(NetErr::Reset)),
            Got::Again => {
                let _ = flush(s, c);
                match eintr(|| recv(s, RECORD)) {
                    Err(e) if again(&e) => return None,
                    Err(e) => return Some(Err(e.into())),
                    // A failure shows on the next `read`; an empty `b` is the transport's EOF.
                    Ok(b) => {
                        eof = b.is_empty();
                        let _ = c.feed(&b);
                    }
                }
            }
        }
    }
}

/// `tls-write`'s loop: hands `b[*off..]` to the client and sends its ciphertext. `None` parks
/// for writability, `*off` keeping the plaintext the client has taken.
fn write(e: &mut Sock, b: &[u8], off: &mut usize) -> Option<Result<(), NetErr>> {
    let Some((s, c)) = e.halves() else {
        return Some(Err(NetErr::Closed));
    };
    loop {
        if *off < b.len() {
            match c.write(&b[*off..]) {
                Ok(k) => *off += k,
                // Defensive: `tls-close` closes the socket with the client, so `halves` has
                // already said Closed. A write after `close` is a closed TlsConn, never a TLS
                // failure.
                Err(_) if c.failure().is_none() => return Some(Err(NetErr::Closed)),
                Err(_) => return Some(Err(after_handshake(c))),
            }
        }
        match flush(s, c) {
            Err(n) => return Some(Err(n)),
            Ok(false) => return None,
            Ok(true) if *off >= b.len() => return Some(Ok(())),
            Ok(true) => {}
        }
    }
}

impl Machine<'_, '_, '_> {
    pub(crate) fn tls_prim(&mut self, p: Prim, a: &[Word]) -> Result<PrimResult, Fault> {
        use Prim::*;
        let v = match p {
            TlsConnect => return self.tls_connect(a[0], a[1], a[2]),
            TlsRead => {
                let id = self.tls_of(a[1])?;
                let n = self.read_size(a[0])?;
                let r = match self.usable_sock(id, Some(Dir::Read))? {
                    Err(e) => Err(e),
                    Ok(_) => {
                        let e = self.heap.sock_mut(id).ok_or_else(freed_socket)?;
                        match read(e, n) {
                            None => return Ok(park(id, Dir::Read, "tls-read")),
                            Some(r) => r,
                        }
                    }
                };
                let r = r.map(|b| self.heap.alloc(Obj::Bytes(b)));
                self.net_result(r)
            }
            TlsWrite => {
                let id = self.tls_of(a[1])?;
                let mut off = self.task().write_off.unwrap_or(0);
                // The write slot is held from the write's start until it returns, as
                // `tcp-write`'s (N4 plan A14); released below, or by `begin_unwind`.
                if self.usable_sock(id, Some(Dir::Write))?.is_ok() {
                    self.hold_write(id);
                }
                // Checked again for the result: Closed, or Busy when another task's write holds
                // the slot (the first check held it only if it was free).
                let r = match self.usable_sock(id, Some(Dir::Write))? {
                    Err(e) => Some(Err(e)),
                    Ok(_) => match self.heap.get_with_sock(a[0], id) {
                        (Some(Obj::Bytes(b)), Some(e)) => write(e, b, &mut off),
                        (_, None) => return Err(freed_socket()),
                        _ => return Err(Fault::internal("expected Bytes")),
                    },
                };
                let Some(r) = r else {
                    self.task_mut().write_off = Some(off);
                    return Ok(park(id, Dir::Write, "tls-write"));
                };
                self.task_mut().write_off = None;
                self.release_write();
                let r = r.map(|_| Word::UNIT);
                self.net_result(r)
            }
            TlsClose => {
                // No slot (plan A21): a parked read or write wakes and finds it closed.
                let id = self.tls_of(a[0])?;
                self.heap.close_sock(id);
                self.wake(Key::Sock(id, Dir::Read));
                self.wake(Key::Sock(id, Dir::Write));
                Word::UNIT
            }
            TlsInfo => {
                let id = self.tls_of(a[0])?;
                let c = self.heap.sock(id).and_then(|s| s.tls.as_deref());
                let (v, alpn) = c.ok_or_else(freed_socket)?.info();
                let (v, alpn) = (v.to_string(), alpn.to_string());
                let v = self.string(v);
                let alpn = self.string(alpn);
                self.pctor(PreludeCtor::Pair, vec![v, alpn])
            }
            _ => return Err(Fault::internal("not a TLS primitive")),
        };
        Ok(if p.yields() {
            PrimResult::Yield(v)
        } else {
            PrimResult::Value(v)
        })
    }

    /// `tls-connect` (plan A4, A5): takes the Conn's descriptor into a new TLS entry, which
    /// `Task.tls_handshake` owns until the handshake ends; a retry after a park drives it on.
    fn tls_connect(&mut self, name: Word, ca: Word, conn: Word) -> Result<PrimResult, Fault> {
        if let Some(id) = self.task().tls_handshake {
            return self.drive_handshake(id);
        }
        let name = self.str(name)?.to_string();
        let ca = match self.heap.get(ca) {
            Some(Obj::Ctor { fields, .. }) if fields.len() == 1 => {
                Some(self.bytes(fields[0])?.to_vec())
            }
            _ => None,
        };
        let cid = self.sock_of(conn, false)?;
        // A closed or busy Conn is left as it was.
        for dir in [Dir::Read, Dir::Write] {
            if let Err(e) = self.usable_sock(cid, Some(dir))? {
                return Ok(self.connect_result(Err(ConnectErr::Net(e))));
            }
        }
        let client = match Client::new(&name, ca.as_deref(), &[]) {
            Ok(c) => c,
            Err(f) => {
                // From here every failure closes the socket (plan A4).
                self.heap.close_sock(cid);
                self.wake(Key::Sock(cid, Dir::Read));
                self.wake(Key::Sock(cid, Dir::Write));
                return Ok(self.connect_result(Err(ConnectErr::Tls(f))));
            }
        };
        let e = self.heap.sock(cid).ok_or_else(freed_socket)?;
        let (local, peer) = (e.local, e.peer);
        let socket = self.heap.take_socket(cid);
        let id = self.heap.add_sock(Sock {
            socket,
            local,
            peer,
            writer: None,
            tls: Some(Box::new(client)),
            sni: name,
            serial: 0, // `add_sock` stamps it
            lost: None,
        });
        self.task_mut().tls_handshake = Some(id);
        self.drive_handshake(id)
    }

    fn drive_handshake(&mut self, id: u32) -> Result<PrimResult, Fault> {
        self.live_sock(id)?;
        let e = self.heap.sock_mut(id).ok_or_else(freed_socket)?;
        let r = match handshake(e) {
            Handshake::Park(dir) => return Ok(park(id, dir, "tls-connect")),
            Handshake::Done => Ok(()),
            Handshake::Failed(f) => Err(f),
        };
        self.task_mut().tls_handshake = None;
        let r = match r {
            Ok(()) => Ok(self.heap.alloc(Obj::TlsConn(id))),
            Err(f) => {
                self.heap.drop_sock(id);
                Err(f)
            }
        };
        Ok(self.connect_result(r))
    }

    /// `(Ok t)` or `(Err tls-error)`, as a yield's value.
    fn connect_result(&mut self, r: Result<Word, ConnectErr>) -> PrimResult {
        let w = match r {
            Ok(w) => self.pctor(PreludeCtor::Ok, vec![w]),
            Err(e) => {
                let e = self.tls_error(e);
                self.pctor(PreludeCtor::Err, vec![e])
            }
        };
        PrimResult::Yield(w)
    }

    /// The prelude's TlsError for `e` (plan A8).
    fn tls_error(&mut self, e: ConnectErr) -> Word {
        let (c, text) = match e {
            ConnectErr::Net(n) => {
                let n = self.net_error(n);
                return self.pctor(PreludeCtor::TlsNet, vec![n]);
            }
            ConnectErr::Tls(TlsFail::Expired) => return self.pctor(PreludeCtor::Expired, vec![]),
            ConnectErr::Tls(TlsFail::UntrustedRoot) => {
                return self.pctor(PreludeCtor::UntrustedRoot, vec![]);
            }
            ConnectErr::Tls(TlsFail::BadCert(m)) => (PreludeCtor::BadCert, m),
            ConnectErr::Tls(TlsFail::NameMismatch(m)) => (PreludeCtor::NameMismatch, m),
            ConnectErr::Tls(TlsFail::Handshake(m)) => (PreludeCtor::Handshake, m),
        };
        let s = self.string(text);
        self.pctor(c, vec![s])
    }

    /// The `Heap.socks` id of a TlsConn (a fault if it is a placeholder, D2b B8).
    fn tls_of(&self, w: Word) -> Result<u32, Fault> {
        match self.heap.get(w) {
            Some(Obj::TlsConn(id)) => self.live_sock(*id),
            _ => Err(Fault::internal("expected a TlsConn")),
        }
    }
}
