//! The C ABI (plan A2) from Rust, through the raw functions, against the local test PKI and test
//! server (plan Task 4). Run with `cargo test -p alang-tls --features capi`.
#![cfg(feature = "capi")]

use std::io::{Read, Write};
use std::net::TcpStream;
use std::ptr;
use std::time::Duration;

use alang_tls::capi::*;
use alang_tls_testkit::{Ca, Mode, Validity, serve, serve_with};

const SANS: &[&str] = &["localhost", "127.0.0.1"];

/// An owned handle, freed on drop.
struct H(*mut Tls);

impl Drop for H {
    fn drop(&mut self) {
        unsafe { alang_tls_free(self.0) }
    }
}

fn new(name: &str, pem: Option<&str>, alpn: &[u8]) -> H {
    let (p, n, has) = match pem {
        Some(s) => (s.as_ptr(), s.len(), 1),
        None => (ptr::null(), 0, 0),
    };
    let t = unsafe {
        alang_tls_new(
            name.as_ptr(),
            name.len(),
            p,
            n,
            has,
            alpn.as_ptr(),
            alpn.len(),
        )
    };
    assert!(!t.is_null());
    H(t)
}

/// (kind, message) from `alang_tls_error`.
fn error(t: &H) -> (i32, String) {
    let mut m: *const u8 = ptr::null();
    let mut l = 0usize;
    let k = unsafe { alang_tls_error(t.0, &mut m, &mut l) };
    let s = if l == 0 {
        String::new()
    } else {
        String::from_utf8(unsafe { std::slice::from_raw_parts(m, l) }.to_vec()).unwrap()
    };
    (k, s)
}

fn wants(t: &H) -> i32 {
    unsafe { alang_tls_wants(t.0) }
}

/// Sends every pending ciphertext byte.
fn flush(t: &H, s: &mut TcpStream) {
    loop {
        let mut p: *const u8 = ptr::null();
        let n = unsafe { alang_tls_take(t.0, &mut p) };
        if n == 0 {
            return;
        }
        let b = unsafe { std::slice::from_raw_parts(p, n) };
        match s.write(b) {
            Ok(k) => unsafe { alang_tls_sent(t.0, k) },
            Err(_) => return,
        }
    }
}

/// One socket read fed in (a socket error reads as EOF); returns `alang_tls_feed`'s result.
fn pump(t: &H, s: &mut TcpStream) -> i32 {
    let mut buf = vec![0u8; 16384];
    let n = s.read(&mut buf).unwrap_or(0);
    let r = unsafe { alang_tls_feed(t.0, buf.as_ptr(), n) };
    flush(t, s);
    r
}

fn tcp(port: u16) -> TcpStream {
    let s = TcpStream::connect(("127.0.0.1", port)).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    s
}

/// Handshakes; the feed result that ended it (0 on success).
fn handshake(t: &H, s: &mut TcpStream) -> i32 {
    while wants(t) & 4 != 0 {
        flush(t, s);
        let r = pump(t, s);
        if r != 0 {
            return r;
        }
    }
    flush(t, s);
    0
}

fn read(t: &H, buf: &mut [u8]) -> i64 {
    unsafe { alang_tls_read(t.0, buf.as_mut_ptr(), buf.len()) }
}

fn write(t: &H, b: &[u8]) -> usize {
    unsafe { alang_tls_write(t.0, b.as_ptr(), b.len()) }
}

fn info(t: &H) -> (String, String) {
    let (mut v, mut vl, mut a, mut al) = (ptr::null(), 0usize, ptr::null(), 0usize);
    unsafe { alang_tls_info(t.0, &mut v, &mut vl, &mut a, &mut al) };
    let s = |p: *const u8, l: usize| {
        if l == 0 {
            String::new()
        } else {
            String::from_utf8(unsafe { std::slice::from_raw_parts(p, l) }.to_vec()).unwrap()
        }
    };
    (s(v, vl), s(a, al))
}

/// Reads until a non-data, non-AGAIN result.
fn read_end(t: &H, s: &mut TcpStream) -> i64 {
    let mut b = [0u8; 100];
    loop {
        match read(t, &mut b) {
            n if n > 0 => {}
            ALANG_TLS_AGAIN => {
                pump(t, s);
            }
            n => return n,
        }
    }
}

#[test]
fn a_handshake_and_an_echo_through_the_c_abi() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(SANS, Validity::Good), Mode::Echo);
    let t = new("localhost", Some(&ca.pem), &[]);
    // Before anything: handshaking, with the ClientHello pending.
    assert_eq!(wants(&t) & 6, 6, "{}", wants(&t));
    assert_eq!(info(&t), (String::new(), String::new()));
    let mut s = tcp(srv.port);
    assert_eq!(handshake(&t, &mut s), 0);
    assert_eq!(error(&t), (0, String::new()));
    assert_eq!(wants(&t) & 4, 0);
    assert_eq!(info(&t), ("TLSv1.3".to_string(), String::new()));
    // An empty buffer is AGAIN.
    assert_eq!(read(&t, &mut []), ALANG_TLS_AGAIN);

    assert_eq!(write(&t, b"hello"), 5);
    flush(&t, &mut s);
    let mut got = Vec::new();
    let mut b = [0u8; 3];
    while got.len() < 5 {
        match read(&t, &mut b) {
            n if n > 0 => got.extend_from_slice(&b[..n as usize]),
            ALANG_TLS_AGAIN => assert_eq!(pump(&t, &mut s), 0),
            n => panic!("read gave {n}"),
        }
    }
    assert_eq!(got, b"hello");

    unsafe { alang_tls_close(t.0) };
    flush(&t, &mut s);
    // A write after close accepts nothing and isn't a failure of the connection.
    assert_eq!(write(&t, b"x"), 0);
    assert_eq!(error(&t), (0, String::new()));
    assert_eq!(read_end(&t, &mut s), ALANG_TLS_CLOSE_NOTIFY);
}

#[test]
fn certificate_failures_have_their_kinds() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(&["localhost"], Validity::Good), Mode::Echo);
    let t = new("example.test", Some(&ca.pem), &[]);
    let mut s = tcp(srv.port);
    assert_eq!(handshake(&t, &mut s), ALANG_TLS_NAME_MISMATCH);
    let (k, m) = error(&t);
    assert_eq!(k, 2);
    assert!(
        !m.is_empty() && !m.starts_with("invalid peer certificate"),
        "{m}"
    );
    assert_eq!(read(&t, &mut [0u8; 8]), ALANG_TLS_FAILED);
    assert_eq!(wants(&t) & 1, 0);

    let srv = serve(&ca.leaf(SANS, Validity::Expired), Mode::Echo);
    let t = new("localhost", Some(&ca.pem), &[]);
    let mut s = tcp(srv.port);
    assert_eq!(handshake(&t, &mut s), ALANG_TLS_EXPIRED);
    assert_eq!(error(&t), (3, String::new()));
    // A failed connection takes no plaintext.
    assert_eq!(write(&t, b"x"), 0);
    assert_eq!(error(&t), (3, String::new()));
}

#[test]
fn a_failure_after_the_handshake_is_kind_6() {
    let ca = Ca::new("alang test CA");
    let srv = serve_with(&ca.leaf(SANS, Validity::Good), |_, s| {
        while s.conn.is_handshaking() {
            if s.conn.complete_io(&mut s.sock).is_err() {
                return;
            }
        }
        // The session tickets, then garbage.
        while s.conn.wants_write() {
            if s.conn.write_tls(&mut s.sock).is_err() {
                return;
            }
        }
        // Not a TLS record.
        let _ = s.sock.write_all(b"this is not a TLS record at all");
        let _ = s.sock.flush();
        let mut b = [0u8; 1024];
        while matches!(s.sock.read(&mut b), Ok(n) if n > 0) {}
    });
    let t = new("localhost", Some(&ca.pem), &[]);
    let mut s = tcp(srv.port);
    assert_eq!(handshake(&t, &mut s), 0);
    assert_eq!(read_end(&t, &mut s), ALANG_TLS_FAILED);
    let (k, m) = error(&t);
    assert_eq!(k, ALANG_TLS_AFTER_HANDSHAKE);
    assert!(!m.is_empty(), "kind 6 has a message");
    assert_eq!(write(&t, b"x"), 0);
}

#[test]
fn a_setup_failure_is_a_handle_that_reports_it() {
    // A bad server name.
    let t = new("not a name!", None, &[]);
    let (k, m) = error(&t);
    assert_eq!(k, ALANG_TLS_HANDSHAKE);
    assert!(m.contains("invalid server name"), "{m}");
    assert_eq!(wants(&t), 0);
    let mut p: *const u8 = ptr::null();
    assert_eq!(unsafe { alang_tls_take(t.0, &mut p) }, 0);
    assert_eq!(
        unsafe { alang_tls_feed(t.0, b"x".as_ptr(), 1) },
        ALANG_TLS_HANDSHAKE
    );
    assert_eq!(read(&t, &mut [0u8; 8]), ALANG_TLS_FAILED);
    assert_eq!(write(&t, b"x"), 0);
    unsafe { alang_tls_close(t.0) };
    unsafe { alang_tls_sent(t.0, 3) };
    assert_eq!(info(&t), (String::new(), String::new()));

    // A PEM without a certificate.
    let t = new("localhost", Some("nothing here"), &[]);
    let (k, m) = error(&t);
    assert_eq!(k, ALANG_TLS_BAD_CERT);
    assert!(m.starts_with("extra-ca:"), "{m}");

    // A server name that isn't UTF-8.
    let name = [0xffu8, 0xfe];
    let t = H(unsafe { alang_tls_new(name.as_ptr(), 2, ptr::null(), 0, 0, ptr::null(), 0) });
    assert_eq!(error(&t).0, ALANG_TLS_HANDSHAKE);

    // A malformed ALPN list (a length past the end).
    let t = new("localhost", None, &[5, b'h']);
    let (k, m) = error(&t);
    assert_eq!(k, ALANG_TLS_HANDSHAKE);
    assert!(m.contains("ALPN"), "{m}");
}

#[test]
fn an_alpn_list_is_length_prefixed() {
    let t = new("localhost", None, b"\x08http/1.1\x02h2");
    // Either fine, or this box has no system CA certificates (A5); never an ALPN error.
    let (k, m) = error(&t);
    assert!(k == 0 || m.contains("no CA certificates"), "{k} {m}");
}

#[test]
fn null_handles_are_harmless() {
    let n = ptr::null_mut();
    unsafe {
        alang_tls_free(n);
        alang_tls_close(n);
        alang_tls_sent(n, 1);
        assert_eq!(alang_tls_wants(n), 0);
        assert_eq!(alang_tls_read(n, ptr::null_mut(), 0), ALANG_TLS_FAILED);
        assert_eq!(alang_tls_write(n, ptr::null(), 0), 0);
    }
}

#[test]
fn eof_mid_handshake_is_kind_5() {
    let t = new("localhost", None, &[]);
    if error(&t).0 != 0 {
        // No system CA certificates on this box (A5): nothing to handshake.
        return;
    }
    // The ClientHello is pending; the transport ends before any answer.
    let mut p: *const u8 = ptr::null();
    assert!(unsafe { alang_tls_take(t.0, &mut p) } > 0);
    assert_eq!(
        unsafe { alang_tls_feed(t.0, ptr::null(), 0) },
        ALANG_TLS_HANDSHAKE
    );
    assert_eq!(
        error(&t),
        (
            ALANG_TLS_HANDSHAKE,
            "connection closed during the handshake".to_string()
        )
    );
    assert_eq!(read(&t, &mut [0u8; 8]), ALANG_TLS_FAILED);
}

#[test]
fn has_pem_with_no_pem_is_bad_cert() {
    let name = "localhost";
    let empty = [0u8; 0];
    for pem in [ptr::null(), empty.as_ptr()] {
        let t = H(unsafe { alang_tls_new(name.as_ptr(), name.len(), pem, 0, 1, ptr::null(), 0) });
        let (k, m) = error(&t);
        assert_eq!(k, ALANG_TLS_BAD_CERT);
        assert!(m.starts_with("extra-ca:"), "{m}");
    }
}

#[test]
fn take_with_a_null_out_pointer_still_reports_the_length() {
    let t = new("localhost", None, &[]);
    if error(&t).0 != 0 {
        return;
    }
    let n = unsafe { alang_tls_take(t.0, ptr::null_mut()) };
    assert!(n > 0);
    // The same bytes are still there, until sent.
    let mut p: *const u8 = ptr::null();
    assert_eq!(unsafe { alang_tls_take(t.0, &mut p) }, n);
    assert!(!p.is_null());
    unsafe { alang_tls_sent(t.0, n) };
    assert_eq!(unsafe { alang_tls_take(t.0, &mut p) }, 0);
    assert!(p.is_null());
}
