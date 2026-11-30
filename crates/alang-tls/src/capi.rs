//! The C ABI over `Client` (N6 plan A2), for the native runtime. Built into
//! `libalang_tls.a` by alang-llvm's build.rs (A9); the rlib the interpreter uses leaves it out.
//!
//! ```c
//! typedef struct AlangTls AlangTls;
//! AlangTls *alang_tls_new(const uint8_t *name, size_t name_len, const uint8_t *pem, size_t pem_len,
//!                         int has_pem, const uint8_t *alpn, size_t alpn_len);
//! int      alang_tls_feed(AlangTls *, const uint8_t *p, size_t n);
//! size_t   alang_tls_take(AlangTls *, const uint8_t **p);
//! void     alang_tls_sent(AlangTls *, size_t n);
//! int64_t  alang_tls_read(AlangTls *, uint8_t *p, size_t cap);
//! size_t   alang_tls_write(AlangTls *, const uint8_t *p, size_t n);
//! void     alang_tls_close(AlangTls *);
//! int      alang_tls_wants(const AlangTls *);
//! int      alang_tls_error(const AlangTls *, const uint8_t **msg, size_t *len);
//! void     alang_tls_info(const AlangTls *, const uint8_t **ver, size_t *vl,
//!                         const uint8_t **alpn, size_t *al);
//! void     alang_tls_free(AlangTls *);
//! ```
//!
//! - `alang_tls_new` never returns NULL: a setup failure (a bad name, a bad PEM, no CA
//!   certificates, a malformed ALPN list) is held by the handle and reported by
//!   `alang_tls_error`; every other call on such a handle does nothing (`feed` returns the
//!   error's kind, `read` FAILED, `take`/`write`/`wants` 0).
//! - `alpn` is the ALPN extension's list body: each protocol name is one length byte, then that
//!   many bytes. Empty: no ALPN.
//! - Error kinds: 1 BadCert, 2 NameMismatch, 3 Expired, 4 UntrustedRoot, 5 Handshake (or a setup
//!   failure), 6 a failure after the handshake. A kind 6 message is what follows `tls: ` in
//!   `(NetOther "tls: …")` (`TlsFail::late_text`), the same as the interpreter's.
//! - `alang_tls_write` returns how much plaintext was taken. 0 means one of: rustls's buffer is
//!   full (send what `take` gives, then retry), the connection has failed (`alang_tls_error` is
//!   non-zero), or `alang_tls_close` was called on this handle. The last is the caller's own
//!   state, not a failure: it reads as a closed TlsConn, and `alang_tls_error` stays 0.
//! - Strings are UTF-8 with a length, never NUL-terminated. Every pointer handed out is
//!   borrowed from the handle until the next call on it.
//! - A NULL handle is accepted everywhere and does nothing.
//! - One call at a time per handle: a handle isn't thread-safe, so the caller serialises calls
//!   on it (the runtime holds the socket's lock). Different handles are independent.
//! - After a failure, `alang_tls_wants` may still report bits 2 (output: the alert) and 4 (a
//!   handshake that never finished). Don't loop on bit 4: check `alang_tls_feed`'s result, or
//!   `alang_tls_error`, after every feed.
//! - Every body runs under `catch_unwind`. The staticlib is built with `panic=abort`, so there a
//!   panic aborts the program and never unwinds into C. Built with unwinding (the Rust tests),
//!   a caught panic should make the call return its "nothing" value, but that's a backstop,
//!   not a contract.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr;

use crate::{Client, Got, TlsFail};

pub const ALANG_TLS_BAD_CERT: i32 = 1;
pub const ALANG_TLS_NAME_MISMATCH: i32 = 2;
pub const ALANG_TLS_EXPIRED: i32 = 3;
pub const ALANG_TLS_UNTRUSTED_ROOT: i32 = 4;
pub const ALANG_TLS_HANDSHAKE: i32 = 5;
pub const ALANG_TLS_AFTER_HANDSHAKE: i32 = 6;

pub const ALANG_TLS_AGAIN: i64 = 0;
pub const ALANG_TLS_CLOSE_NOTIFY: i64 = -1;
pub const ALANG_TLS_TRUNCATED: i64 = -2;
pub const ALANG_TLS_FAILED: i64 = -3;

pub const ALANG_TLS_WANTS_INPUT: i32 = 1;
pub const ALANG_TLS_WANTS_OUTPUT: i32 = 2;
pub const ALANG_TLS_WANTS_HANDSHAKE: i32 = 4;

/// The handle C sees as `AlangTls`: a client, or the reason it couldn't be made.
pub struct Tls {
    c: Option<Client>,
    setup: Option<TlsFail>,
}

impl Tls {
    /// The failure to report, and its kind (A2).
    fn error(&self) -> Option<(i32, &str)> {
        if let Some(f) = &self.setup {
            return Some((f.kind(), f.text()));
        }
        let c = self.c.as_ref()?;
        let f = c.failure()?;
        Some(if c.handshook() {
            (ALANG_TLS_AFTER_HANDSHAKE, f.late_text())
        } else {
            (f.kind(), f.text())
        })
    }

    fn kind(&self) -> i32 {
        self.error().map_or(0, |(k, _)| k)
    }
}

/// Runs `f`, or gives `d` if it panics.
fn guard<R>(d: R, f: impl FnOnce() -> R) -> R {
    catch_unwind(AssertUnwindSafe(f)).unwrap_or(d)
}

/// `p[..n]`, with NULL or 0 as the empty slice.
///
/// # Safety
/// A non-NULL `p` must point at `n` readable bytes that outlive the use.
unsafe fn bytes<'a>(p: *const u8, n: usize) -> &'a [u8] {
    if p.is_null() || n == 0 {
        &[]
    } else {
        // SAFETY: the caller's contract.
        unsafe { std::slice::from_raw_parts(p, n) }
    }
}

/// Writes `s` to `*p` and `*l` (either may be NULL).
///
/// # Safety
/// Non-NULL `p` and `l` must be writable.
unsafe fn put(s: &[u8], p: *mut *const u8, l: *mut usize) {
    // SAFETY: the caller's contract.
    unsafe {
        if !p.is_null() {
            *p = s.as_ptr();
        }
        if !l.is_null() {
            *l = s.len();
        }
    }
}

/// The ALPN extension's list body as protocol names.
fn alpn_list(mut b: &[u8]) -> Option<Vec<&[u8]>> {
    let mut v = Vec::new();
    while let Some((&n, rest)) = b.split_first() {
        let n = n as usize;
        if n == 0 || rest.len() < n {
            return None;
        }
        v.push(&rest[..n]);
        b = &rest[n..];
    }
    Some(v)
}

fn setup(name: &[u8], pem: Option<&[u8]>, alpn: &[u8]) -> Result<Client, TlsFail> {
    let name = std::str::from_utf8(name)
        .map_err(|_| TlsFail::Handshake("invalid server name (not UTF-8)".into()))?;
    let alpn = alpn_list(alpn).ok_or_else(|| TlsFail::Handshake("invalid ALPN list".into()))?;
    Client::new(name, pem, &alpn)
}

/// A client for `name`, trusting the OS store plus `pem` (when `has_pem`), offering `alpn`.
/// Never NULL; see the module docs.
///
/// # Safety
/// Each non-NULL pointer must point at its length's readable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_new(
    name: *const u8,
    name_len: usize,
    pem: *const u8,
    pem_len: usize,
    has_pem: i32,
    alpn: *const u8,
    alpn_len: usize,
) -> *mut Tls {
    let t = guard(
        Tls {
            c: None,
            setup: Some(TlsFail::Handshake("internal error in alang_tls_new".into())),
        },
        || {
            // SAFETY: the caller's contract.
            let (name, pem, alpn) = unsafe {
                (
                    bytes(name, name_len),
                    (has_pem != 0).then(|| bytes(pem, pem_len)),
                    bytes(alpn, alpn_len),
                )
            };
            match setup(name, pem, alpn) {
                Ok(c) => Tls {
                    c: Some(c),
                    setup: None,
                },
                Err(f) => Tls {
                    c: None,
                    setup: Some(f),
                },
            }
        },
    );
    Box::into_raw(Box::new(t))
}

/// Ciphertext from the transport; `n == 0` is the transport's EOF. 0, or the error kind
/// `alang_tls_error` would report.
///
/// # Safety
/// `t` is NULL or from `alang_tls_new` and not freed; a non-NULL `p` points at `n` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_feed(t: *mut Tls, p: *const u8, n: usize) -> i32 {
    guard(ALANG_TLS_HANDSHAKE, || {
        // SAFETY: the caller's contract.
        let Some(t) = (unsafe { t.as_mut() }) else {
            return 0;
        };
        if let Some(c) = t.c.as_mut() {
            // SAFETY: the caller's contract.
            let _ = c.feed(unsafe { bytes(p, n) });
        }
        t.kind()
    })
}

/// The ciphertext to send, at `*p`, borrowed until the next call; its length is returned.
///
/// # Safety
/// `t` as for `alang_tls_feed`; a non-NULL `p` is writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_take(t: *mut Tls, p: *mut *const u8) -> usize {
    guard(0, || {
        // SAFETY: the caller's contract.
        let o: &[u8] = match unsafe { t.as_mut() }.and_then(|t| t.c.as_mut()) {
            Some(c) => c.outgoing(),
            None => &[],
        };
        // SAFETY: the caller's contract.
        unsafe { put(o, p, ptr::null_mut()) };
        if o.is_empty() && !p.is_null() {
            // SAFETY: the caller's contract.
            unsafe { *p = ptr::null() };
        }
        o.len()
    })
}

/// `n` bytes of what `alang_tls_take` gave were sent.
///
/// # Safety
/// `t` as for `alang_tls_feed`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_sent(t: *mut Tls, n: usize) {
    guard((), || {
        // SAFETY: the caller's contract.
        if let Some(c) = unsafe { t.as_mut() }.and_then(|t| t.c.as_mut()) {
            c.sent(n);
        }
    })
}

/// Plaintext into `p[..cap]`: > 0 bytes, or `ALANG_TLS_AGAIN` (0), `_CLOSE_NOTIFY` (-1),
/// `_TRUNCATED` (-2), `_FAILED` (-3).
///
/// # Safety
/// `t` as for `alang_tls_feed`; a non-NULL `p` points at `cap` writable bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_read(t: *mut Tls, p: *mut u8, cap: usize) -> i64 {
    guard(ALANG_TLS_FAILED, || {
        // SAFETY: the caller's contract.
        let Some(c) = unsafe { t.as_mut() }.and_then(|t| t.c.as_mut()) else {
            return ALANG_TLS_FAILED;
        };
        let buf: &mut [u8] = if p.is_null() || cap == 0 {
            &mut []
        } else {
            // SAFETY: the caller's contract.
            unsafe { std::slice::from_raw_parts_mut(p, cap) }
        };
        match c.read(buf) {
            // `cap` fits in an isize, so `k` in an i64.
            Got::Data(k) => k as i64,
            Got::Again => ALANG_TLS_AGAIN,
            Got::CloseNotify => ALANG_TLS_CLOSE_NOTIFY,
            Got::Truncated => ALANG_TLS_TRUNCATED,
            Got::Failed => ALANG_TLS_FAILED,
        }
    })
}

/// Plaintext in; how much was taken. 0: see the module docs.
///
/// # Safety
/// `t` as for `alang_tls_feed`; a non-NULL `p` points at `n` bytes.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_write(t: *mut Tls, p: *const u8, n: usize) -> usize {
    guard(0, || {
        // SAFETY: the caller's contract.
        match unsafe { t.as_mut() }.and_then(|t| t.c.as_mut()) {
            // SAFETY: the caller's contract.
            Some(c) => c.write(unsafe { bytes(p, n) }).unwrap_or(0),
            None => 0,
        }
    })
}

/// Queues close_notify (once).
///
/// # Safety
/// `t` as for `alang_tls_feed`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_close(t: *mut Tls) {
    guard((), || {
        // SAFETY: the caller's contract.
        if let Some(c) = unsafe { t.as_mut() }.and_then(|t| t.c.as_mut()) {
            c.close();
        }
    })
}

/// Bits: `ALANG_TLS_WANTS_INPUT` (1) more ciphertext wanted, `_OUTPUT` (2) ciphertext to send,
/// `_HANDSHAKE` (4) still handshaking. 0 for a setup failure.
///
/// # Safety
/// `t` as for `alang_tls_feed`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_wants(t: *const Tls) -> i32 {
    guard(0, || {
        // SAFETY: the caller's contract.
        let Some(c) = unsafe { t.as_ref() }.and_then(|t| t.c.as_ref()) else {
            return 0;
        };
        let mut w = 0;
        if c.wants_input() {
            w |= ALANG_TLS_WANTS_INPUT;
        }
        if c.has_output() {
            w |= ALANG_TLS_WANTS_OUTPUT;
        }
        if c.handshaking() {
            w |= ALANG_TLS_WANTS_HANDSHAKE;
        }
        w
    })
}

/// The failure's kind (0 for none), with its message at `*msg`/`*len` ("" for none).
///
/// # Safety
/// `t` as for `alang_tls_feed`; non-NULL `msg` and `len` are writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_error(
    t: *const Tls,
    msg: *mut *const u8,
    len: *mut usize,
) -> i32 {
    guard(0, || {
        // SAFETY: the caller's contract.
        let (k, m) = unsafe { t.as_ref() }
            .and_then(Tls::error)
            .unwrap_or((0, ""));
        // SAFETY: the caller's contract.
        unsafe { put(m.as_bytes(), msg, len) };
        k
    })
}

/// The negotiated version (`TLSv1.3`, `TLSv1.2`) and ALPN protocol, both "" before the
/// handshake ends (A20).
///
/// # Safety
/// `t` as for `alang_tls_feed`; each non-NULL out-pointer is writable.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_info(
    t: *const Tls,
    ver: *mut *const u8,
    vl: *mut usize,
    alpn: *mut *const u8,
    al: *mut usize,
) {
    guard((), || {
        // SAFETY: the caller's contract.
        let (v, a) = unsafe { t.as_ref() }
            .and_then(|t| t.c.as_ref())
            .map_or(("", ""), Client::info);
        // SAFETY: the caller's contract.
        unsafe {
            put(v.as_bytes(), ver, vl);
            put(a.as_bytes(), alpn, al);
        }
    })
}

/// Frees the handle (sending nothing: queue close_notify and send it first).
///
/// # Safety
/// `t` is NULL or from `alang_tls_new`, and is not used again.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn alang_tls_free(t: *mut Tls) {
    guard((), || {
        if !t.is_null() {
            // SAFETY: the caller's contract.
            drop(unsafe { Box::from_raw(t) });
        }
    })
}
