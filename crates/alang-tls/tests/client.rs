//! The sans-IO client against the local test PKI and test server (plan Task 1).
//! A blocking driver over `TcpStream` plays the part of N4's sockets.

use std::io::{Read, Write};
use std::net::{Shutdown, TcpStream};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use alang_tls::{Client, Got, TlsFail};
use alang_tls_testkit::{Ca, Eku, Mode, TlsStream, Validity, serve, serve_raw, serve_with};

const SANS: &[&str] = &["localhost", "127.0.0.1"];

fn tcp(port: u16) -> TcpStream {
    let s = TcpStream::connect(("127.0.0.1", port)).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    s
}

/// Sends every pending ciphertext byte.
fn flush(c: &mut Client, s: &mut TcpStream) {
    loop {
        let o = c.outgoing();
        if o.is_empty() {
            return;
        }
        let n = match s.write(o) {
            Ok(n) => n,
            Err(_) => return,
        };
        c.sent(n);
    }
}

/// Reads from the socket into the client. A socket error reads as EOF.
fn pump(c: &mut Client, s: &mut TcpStream) -> Result<(), TlsFail> {
    let mut buf = vec![0u8; 16384];
    let n = s.read(&mut buf).unwrap_or(0);
    let r = c.feed(&buf[..n]);
    flush(c, s);
    r
}

fn connect_on(
    mut s: TcpStream,
    name: &str,
    extra: Option<&str>,
) -> Result<(Client, TcpStream), TlsFail> {
    let mut c = Client::new(name, extra.map(str::as_bytes), &[])?;
    while c.handshaking() {
        flush(&mut c, &mut s);
        pump(&mut c, &mut s)?;
    }
    flush(&mut c, &mut s);
    Ok((c, s))
}

fn connect(port: u16, name: &str, extra: Option<&str>) -> Result<(Client, TcpStream), TlsFail> {
    connect_on(tcp(port), name, extra)
}

fn fail(r: Result<(Client, TcpStream), TlsFail>) -> TlsFail {
    match r {
        Ok(_) => panic!("the handshake succeeded"),
        Err(e) => e,
    }
}

/// Reads `want` bytes of plaintext.
fn read_n(c: &mut Client, s: &mut TcpStream, want: usize) -> Vec<u8> {
    let mut got = Vec::new();
    let mut b = [0u8; 100];
    while got.len() < want {
        match c.read(&mut b) {
            Got::Data(k) => got.extend_from_slice(&b[..k]),
            Got::Again => pump(c, s).unwrap(),
            other => panic!("read ended early: {}", describe(&other)),
        }
    }
    got
}

/// Reads until something other than data or Again.
fn read_end(c: &mut Client, s: &mut TcpStream) -> Got {
    let mut b = [0u8; 100];
    loop {
        match c.read(&mut b) {
            Got::Data(_) => {}
            Got::Again => {
                let _ = pump(c, s);
            }
            other => return other,
        }
    }
}

fn describe(g: &Got) -> &'static str {
    match g {
        Got::Data(_) => "Data",
        Got::Again => "Again",
        Got::CloseNotify => "CloseNotify",
        Got::Truncated => "Truncated",
        Got::Failed => "Failed",
    }
}

fn now() -> i64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_secs() as i64
}

#[test]
fn handshake_then_echo_by_name_and_by_ip() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(SANS, Validity::Good), Mode::Echo);
    for name in ["localhost", "127.0.0.1"] {
        let (mut c, mut s) = connect(srv.port, name, Some(&ca.pem)).unwrap();
        assert!(!c.handshaking());
        assert_eq!(c.info(), ("TLSv1.3", ""));
        assert_eq!(c.write(b"hello"), Ok(5));
        flush(&mut c, &mut s);
        assert_eq!(read_n(&mut c, &mut s, 5), b"hello");
        c.close();
        flush(&mut c, &mut s);
        assert!(matches!(c.write(b"x"), Err(TlsFail::Handshake(_))));
        assert!(matches!(read_end(&mut c, &mut s), Got::CloseNotify));
        // A write after close isn't a failure of the connection.
        assert!(c.failure().is_none());
    }
}

#[test]
fn wrong_name_is_name_mismatch() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(&["localhost"], Validity::Good), Mode::Echo);
    match fail(connect(srv.port, "example.test", Some(&ca.pem))) {
        TlsFail::NameMismatch(m) => {
            assert!(!m.is_empty());
            assert!(!m.starts_with("invalid peer certificate"), "{m}");
        }
        e => panic!("{e:?}"),
    }
}

#[test]
fn expired_is_expired() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(SANS, Validity::Expired), Mode::Echo);
    assert_eq!(
        fail(connect(srv.port, "localhost", Some(&ca.pem))),
        TlsFail::Expired
    );
}

#[test]
fn not_yet_valid_is_bad_cert() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(SANS, Validity::NotYet), Mode::Echo);
    assert_eq!(
        fail(connect(srv.port, "localhost", Some(&ca.pem))),
        TlsFail::BadCert("certificate not valid yet".into())
    );
}

#[test]
fn another_ca_is_untrusted_root() {
    let ca = Ca::new("alang test CA");
    let other = Ca::new("other CA");
    let srv = serve(&other.leaf(SANS, Validity::Good), Mode::Echo);
    assert_eq!(
        fail(connect(srv.port, "localhost", Some(&ca.pem))),
        TlsFail::UntrustedRoot
    );
    match connect(srv.port, "localhost", None) {
        Err(TlsFail::UntrustedRoot) => {}
        // A Linux box without system CA certificates can't build the verifier at all (A5).
        Err(TlsFail::Handshake(m)) if m.contains("no CA certificates") => {}
        Err(e) => panic!("{e:?}"),
        Ok(_) => panic!("the handshake succeeded"),
    }
}

#[test]
fn client_auth_only_eku_is_bad_cert() {
    let ca = Ca::new("alang test CA");
    let srv = serve(
        &ca.leaf_eku(SANS, Validity::Good, Eku::ClientAuth),
        Mode::Echo,
    );
    match fail(connect(srv.port, "localhost", Some(&ca.pem))) {
        TlsFail::BadCert(m) => assert!(!m.is_empty()),
        e => panic!("{e:?}"),
    }
}

#[test]
fn a_non_tls_peer_is_handshake() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(SANS, Validity::Good), Mode::Plain);
    match fail(connect(srv.port, "localhost", Some(&ca.pem))) {
        TlsFail::Handshake(m) => assert!(!m.is_empty()),
        e => panic!("{e:?}"),
    }
}

#[test]
fn eof_during_the_handshake_is_handshake() {
    let ca = Ca::new("alang test CA");
    // Reads the ClientHello, then closes without a word.
    let srv = serve_raw(|_, tcp| {
        let mut b = [0u8; 4096];
        let _ = tcp.read(&mut b);
        let _ = tcp.shutdown(Shutdown::Write);
        let _ = tcp.set_read_timeout(Some(Duration::from_secs(10)));
        while matches!(tcp.read(&mut b), Ok(n) if n > 0) {}
    });
    assert_eq!(
        fail(connect(srv.port, "localhost", Some(&ca.pem))),
        TlsFail::Handshake("connection closed during the handshake".into())
    );
}

#[test]
fn truncation_reads_as_truncated() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(SANS, Validity::Good), Mode::Truncate);
    let (mut c, mut s) = connect(srv.port, "localhost", Some(&ca.pem)).unwrap();
    assert_eq!(c.write(b"hello"), Ok(5));
    flush(&mut c, &mut s);
    assert_eq!(read_n(&mut c, &mut s, 5), b"hello");
    assert!(matches!(read_end(&mut c, &mut s), Got::Truncated));
    // Truncation is not a TLS failure.
    assert!(c.failure().is_none());
}

#[test]
fn errors_are_sticky() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(SANS, Validity::Expired), Mode::Echo);
    let mut s = tcp(srv.port);
    let mut c = Client::new("localhost", Some(ca.pem.as_bytes()), &[]).unwrap();
    let mut r = Ok(());
    while r.is_ok() && c.handshaking() {
        flush(&mut c, &mut s);
        r = pump(&mut c, &mut s);
    }
    assert_eq!(r, Err(TlsFail::Expired));
    assert_eq!(c.failure(), Some(&TlsFail::Expired));
    assert_eq!(c.feed(b"more"), Err(TlsFail::Expired));
    assert!(matches!(c.read(&mut [0u8; 10]), Got::Failed));
    assert_eq!(c.write(b"x"), Err(TlsFail::Expired));
    assert!(!c.wants_input());
}

/// A TLS application-data record that can't decrypt: a fatal error after the handshake.
const GARBAGE: &[u8] = &[
    0x17, 0x03, 0x03, 0x00, 0x20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
];

/// Server scripts that handshake and then write GARBAGE: `coalesced` sends it right behind the
/// server's Finished (one read holds both); otherwise after the whole handshake.
fn garbage_after_handshake(coalesced: bool) -> impl Fn(usize, &mut TlsStream) + Send + Sync {
    move |_, s| {
        if coalesced {
            // Read until the ClientHello yields the server's flight, then send it with GARBAGE.
            while !s.conn.wants_write() {
                if s.conn.read_tls(&mut s.sock).unwrap_or(0) == 0 {
                    return;
                }
                if s.conn.process_new_packets().is_err() {
                    return;
                }
            }
            let mut out = Vec::new();
            while s.conn.wants_write() {
                let _ = s.conn.write_tls(&mut out);
            }
            out.extend_from_slice(GARBAGE);
            let _ = s.sock.write_all(&out);
        } else {
            if s.conn.complete_io(&mut s.sock).is_err() {
                return;
            }
            while s.conn.wants_write() {
                let _ = s.conn.write_tls(&mut s.sock);
            }
            let _ = s.sock.write_all(GARBAGE);
        }
        let _ = s.sock.set_read_timeout(Some(Duration::from_secs(10)));
        let mut b = [0u8; 4096];
        while matches!(s.sock.read(&mut b), Ok(n) if n > 0) {}
    }
}

#[test]
fn a_failure_after_the_handshake_keeps_the_handshake() {
    let ca = Ca::new("alang test CA");
    for coalesced in [true, false] {
        let leaf = ca.leaf(SANS, Validity::Good);
        let srv = serve_with(&leaf, garbage_after_handshake(coalesced));
        let mut s = tcp(srv.port);
        let mut c = Client::new("localhost", Some(ca.pem.as_bytes()), &[]).unwrap();
        assert!(!c.handshook());
        let mut r = Ok(());
        while r.is_ok() && c.handshaking() {
            flush(&mut c, &mut s);
            r = pump(&mut c, &mut s);
        }
        flush(&mut c, &mut s);
        assert!(c.handshook(), "coalesced={coalesced}");
        let mut b = [0u8; 100];
        let got = match r {
            Err(_) => c.read(&mut b),
            Ok(()) => read_end(&mut c, &mut s),
        };
        assert!(
            matches!(got, Got::Failed),
            "coalesced={coalesced}: {}",
            describe(&got)
        );
        assert!(c.handshook());
        match c.failure() {
            Some(TlsFail::Handshake(m)) => assert!(!m.is_empty()),
            f => panic!("coalesced={coalesced}: {f:?}"),
        }
        assert!(matches!(c.read(&mut b), Got::Failed));
        assert_eq!(c.info(), ("TLSv1.3", ""));
    }
}

#[test]
fn bad_pem_and_bad_names_fail_at_setup() {
    let truncated = b"-----BEGIN CERTIFICATE-----\nMIIBszCCAVmgAwIBAgIU\n";
    match Client::new("localhost", Some(truncated), &[]) {
        Err(TlsFail::BadCert(m)) => {
            assert!(m.starts_with("extra-ca: "), "{m}");
            assert_ne!(m, "extra-ca: no certificate in the PEM");
        }
        Err(e) => panic!("{e:?}"),
        Ok(_) => panic!("accepted a truncated PEM"),
    }
    match Client::new("localhost", Some(b"garbage"), &[]) {
        Err(TlsFail::BadCert(m)) => assert!(m.starts_with("extra-ca:"), "{m}"),
        Err(e) => panic!("{e:?}"),
        Ok(_) => panic!("accepted a bad PEM"),
    }
    for name in ["", "a b"] {
        match Client::new(name, None, &[]) {
            Err(TlsFail::Handshake(m)) => {
                assert_eq!(m, format!("invalid server name `{name}`"))
            }
            Err(e) => panic!("{e:?}"),
            Ok(_) => panic!("accepted the name {name:?}"),
        }
    }
}

#[test]
fn kinds_and_texts_follow_the_c_abi() {
    let all = [
        (TlsFail::BadCert("b".into()), 1, "b"),
        (TlsFail::NameMismatch("n".into()), 2, "n"),
        (TlsFail::Expired, 3, ""),
        (TlsFail::UntrustedRoot, 4, ""),
        (TlsFail::Handshake("h".into()), 5, "h"),
    ];
    for (f, k, t) in all {
        assert_eq!((f.kind(), f.text()), (k, t));
    }
}

#[test]
fn validity_reads_rcgen_certificates() {
    let ca = Ca::new("alang test CA");
    let good = ca.leaf(SANS, Validity::Good);
    let (nb, na) = alang_tls::validity(good.der()).unwrap();
    assert!(nb <= now() && now() <= na, "{nb} {} {na}", now());
    let (_, na) = alang_tls::validity(ca.leaf(SANS, Validity::Expired).der()).unwrap();
    assert!(na < now());
    let (nb, _) = alang_tls::validity(ca.leaf(SANS, Validity::NotYet).der()).unwrap();
    assert!(nb > now());
    let der = good.der();
    assert_eq!(alang_tls::validity(&der[..der.len() / 2]), None);
    assert_eq!(alang_tls::validity(&der[..20]), None);
    assert_eq!(alang_tls::validity(&[]), None);
}

#[test]
fn configs_are_cached() {
    // The extra-CA cache is a 16-entry FIFO shared with the tests running in parallel, each of
    // which adds at most two entries. The pairs below are looked up back to back, so another
    // test would have to add 16 entries in between to evict one.
    if let Ok(a) = alang_tls::config(None, &[]) {
        let b = alang_tls::config(None, &[]).unwrap();
        assert!(Arc::ptr_eq(&a, &b));
    }
    let ca = Ca::new("alang test CA");
    let a = alang_tls::config(Some(ca.pem.as_bytes()), &[]).unwrap();
    let b = alang_tls::config(Some(ca.pem.as_bytes()), &[]).unwrap();
    assert!(Arc::ptr_eq(&a, &b));
    let other = Ca::new("other CA");
    let c = alang_tls::config(Some(other.pem.as_bytes()), &[]).unwrap();
    assert!(!Arc::ptr_eq(&a, &c));
}

#[test]
fn eof_is_kept_while_the_plaintext_buffer_is_full() {
    // rustls's received-plaintext buffer is full past 16 KiB. Just over that, every byte of
    // ciphertext has been taken when the EOF comes, and rustls refuses the EOF itself; at 40 KiB
    // some ciphertext is still held back in the client.
    for n in [16 * 1024 + 1000, 20 * 1024, 40 * 1024] {
        let ca = Ca::new("alang test CA");
        let srv = serve_with(&ca.leaf(SANS, Validity::Good), move |_, s| {
            if s.conn.complete_io(&mut s.sock).is_err() {
                return;
            }
            let _ = s.write_all(&vec![7u8; n]).and_then(|_| s.flush());
            // TCP close without close_notify.
            let _ = s.sock.shutdown(Shutdown::Both);
        });
        let (mut c, mut s) = connect(srv.port, "localhost", Some(&ca.pem)).unwrap();
        // Feed everything up to the EOF without reading any plaintext, ignoring wants_input.
        let mut buf = vec![0u8; 65536];
        loop {
            let k = s.read(&mut buf).unwrap_or(0);
            c.feed(&buf[..k]).unwrap();
            if k == 0 {
                break;
            }
        }
        let mut got = 0;
        let mut b = [0u8; 1000];
        let mut ended = false;
        for _ in 0..1000 {
            match c.read(&mut b) {
                Got::Data(k) => got += k,
                Got::Truncated => {
                    ended = true;
                    break;
                }
                g => panic!("{n}: after {got} bytes: {}", describe(&g)),
            }
        }
        assert!(ended, "{n}: never ended, after {got} bytes");
        assert_eq!(got, n);
    }
}

#[test]
fn a_mebibyte_echoes_under_back_pressure() {
    const N: usize = 1 << 20;
    let ca = Ca::new("alang test CA");
    let srv = serve(&ca.leaf(SANS, Validity::Good), Mode::Echo);
    let (mut c, mut s) = connect(srv.port, "localhost", Some(&ca.pem)).unwrap();
    s.set_nonblocking(true).unwrap();
    let data: Vec<u8> = (0..N).map(|i| (i % 251) as u8).collect();
    let (mut put, mut got) = (0, Vec::with_capacity(N));
    let (mut partial, mut full) = (false, false);
    let mut buf = vec![0u8; 16384];
    let mut plain = [0u8; 4096];
    let deadline = std::time::Instant::now() + Duration::from_secs(60);
    while got.len() < N {
        assert!(
            std::time::Instant::now() < deadline,
            "stuck at {put} sent, {} back",
            got.len()
        );
        let mut progress = false;
        if put < N {
            let chunk = &data[put..(put + 256 * 1024).min(N)];
            let n = c.write(chunk).unwrap();
            if n < chunk.len() && !full {
                // rustls's buffer is full: before anything is flushed, it takes nothing more.
                assert_eq!(c.write(&chunk[n..]), Ok(0));
                full = true;
            }
            partial |= n > 0 && n < chunk.len();
            put += n;
            progress |= n > 0;
        }
        while c.has_output() {
            let o = c.outgoing();
            if o.is_empty() {
                break;
            }
            match s.write(o) {
                Ok(n) => {
                    c.sent(n);
                    progress = true;
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => break,
                Err(e) => panic!("{e}"),
            }
        }
        if c.wants_input() {
            match s.read(&mut buf) {
                Ok(0) => panic!("the server closed"),
                Ok(n) => {
                    c.feed(&buf[..n]).unwrap();
                    progress = true;
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {}
                Err(e) => panic!("{e}"),
            }
        }
        loop {
            match c.read(&mut plain) {
                Got::Data(k) => {
                    got.extend_from_slice(&plain[..k]);
                    progress = true;
                }
                Got::Again => break,
                g => panic!("{}", describe(&g)),
            }
        }
        if !progress {
            std::thread::sleep(Duration::from_millis(1));
        }
    }
    assert!(got == data, "the echo differs");
    assert!(partial, "write never took less than it was given");
    assert!(full, "write never reported a full buffer");
}

/// The only internet test: `cargo test -p alang-tls -- --ignored public_host`.
#[test]
#[ignore]
fn public_host_with_os_roots() {
    let s = TcpStream::connect(("example.com", 443)).unwrap();
    s.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    let (c, _s) = connect_on(s, "example.com", None).unwrap();
    assert!(!c.handshaking());
    assert!(c.info().0.starts_with("TLSv1."));
}
