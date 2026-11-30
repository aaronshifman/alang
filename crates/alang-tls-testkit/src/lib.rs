//! A local test PKI (rcgen) and a rustls test server on loopback, for N6's tests (plan A16).
//! Never used outside dev-dependencies.

use std::io::{Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::time::Duration;

use rcgen::{
    BasicConstraints, CertificateParams, CertifiedIssuer, DnType, ExtendedKeyUsagePurpose, IsCa,
    KeyPair, KeyUsagePurpose,
};
use rustls::pki_types::{CertificateDer, PrivateKeyDer, PrivatePkcs8KeyDer};

pub use rcgen::ExtendedKeyUsagePurpose as Eku;

/// A test certificate authority: `BasicConstraints CA`, `KeyCertSign`, valid 300 days.
pub struct Ca {
    issuer: CertifiedIssuer<'static, KeyPair>,
    /// The CA certificate as PEM, for `Client::new`'s extra CA.
    pub pem: String,
}

/// A server certificate chain (the leaf only) and its PKCS#8 private key.
pub struct Leaf {
    pub chain: Vec<CertificateDer<'static>>,
    key: Vec<u8>,
}

impl Leaf {
    /// The leaf certificate's DER.
    pub fn der(&self) -> &[u8] {
        &self.chain[0]
    }
    fn key(&self) -> PrivateKeyDer<'static> {
        PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(self.key.clone()))
    }
}

/// A leaf's validity window (A16).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Validity {
    /// now − 1 d .. now + 30 d.
    Good,
    /// now − 30 d .. now − 1 d.
    Expired,
    /// now + 2 d .. now + 30 d.
    NotYet,
}

fn now() -> time::OffsetDateTime {
    time::OffsetDateTime::now_utc()
}

fn days(n: i64) -> time::Duration {
    time::Duration::days(n)
}

impl Ca {
    pub fn new(name: &str) -> Ca {
        let mut p = CertificateParams::new(Vec::<String>::new()).expect("CA params");
        p.distinguished_name.push(DnType::CommonName, name);
        p.is_ca = IsCa::Ca(BasicConstraints::Unconstrained);
        p.key_usages = vec![
            KeyUsagePurpose::KeyCertSign,
            KeyUsagePurpose::CrlSign,
            KeyUsagePurpose::DigitalSignature,
        ];
        p.not_before = now() - days(1);
        p.not_after = now() + days(300);
        let key = KeyPair::generate().expect("CA key");
        let issuer = CertifiedIssuer::self_signed(p, key).expect("self-signed CA");
        let pem = issuer.pem();
        Ca { issuer, pem }
    }

    /// A server leaf for `sans` (A16: 30 days, serverAuth).
    pub fn leaf(&self, sans: &[&str], v: Validity) -> Leaf {
        self.leaf_eku(sans, v, ExtendedKeyUsagePurpose::ServerAuth)
    }

    /// A leaf for `sans` carrying only the extended key usage `eku`.
    pub fn leaf_eku(&self, sans: &[&str], v: Validity, eku: ExtendedKeyUsagePurpose) -> Leaf {
        let (nb, na) = match v {
            Validity::Good => (-1, 30),
            Validity::Expired => (-30, -1),
            Validity::NotYet => (2, 30),
        };
        let mut p = CertificateParams::new(sans.iter().map(|s| s.to_string()).collect::<Vec<_>>())
            .expect("leaf params");
        p.distinguished_name.push(DnType::CommonName, sans[0]);
        p.extended_key_usages = vec![eku];
        p.key_usages = vec![KeyUsagePurpose::DigitalSignature];
        p.not_before = now() + days(nb);
        p.not_after = now() + days(na);
        let k = KeyPair::generate().expect("leaf key");
        let c = p.signed_by(&k, &self.issuer).expect("signed leaf");
        Leaf {
            chain: vec![c.der().clone()],
            key: k.serialize_der(),
        }
    }

    /// The PEM as an alang string literal body (newlines escaped), for test programs.
    pub fn pem_literal(&self) -> String {
        self.pem.replace('\n', "\\n")
    }
}

/// What the server does with each accepted connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// Handshake, then echo every byte until the peer's close_notify, then close_notify.
    Echo,
    /// Handshake, echo the first 5 bytes, then close TCP without close_notify.
    Truncate,
    /// Write a plain HTTP response and close: not TLS.
    Plain,
    /// Accept TCP and never send anything (a parked handshake).
    Silent,
    /// Handshake, then read and never write (a parked tls-read).
    Mute,
}

/// A running test server.
pub struct Server {
    /// The loopback port it listens on.
    pub port: u16,
    /// How many connections it has accepted.
    pub conns: Arc<AtomicUsize>,
}

/// A server-side TLS stream, as `serve_with` scripts get it.
pub type TlsStream = rustls::StreamOwned<rustls::ServerConnection, TcpStream>;

/// Serves every connection on 127.0.0.1:0 with `leaf` in its own thread. The listener thread
/// lives until the process ends, which is fine in tests.
pub fn serve(leaf: &Leaf, mode: Mode) -> Server {
    match mode {
        Mode::Plain => plain(),
        Mode::Silent => silent(),
        _ => serve_with(leaf, move |_, s| run_mode(mode, s)),
    }
}

/// Serves each connection with `script(index, tls_stream)`. The handshake runs on the stream's
/// first read or write. Plain and Silent modes use `serve_raw`.
pub fn serve_with(
    leaf: &Leaf,
    script: impl Fn(usize, &mut TlsStream) + Send + Sync + 'static,
) -> Server {
    serve_tls(leaf, true, script)
}

/// `serve_with`, but the server sends no TLS 1.3 session tickets, so it writes nothing after
/// the handshake unless the script does. A client that closes at once then has no unread
/// data, so its close is a FIN rather than a reset, and the script reliably reads what it sent.
pub fn serve_quiet(
    leaf: &Leaf,
    script: impl Fn(usize, &mut TlsStream) + Send + Sync + 'static,
) -> Server {
    serve_tls(leaf, false, script)
}

fn serve_tls(
    leaf: &Leaf,
    tickets: bool,
    script: impl Fn(usize, &mut TlsStream) + Send + Sync + 'static,
) -> Server {
    let provider = Arc::new(rustls::crypto::ring::default_provider());
    let mut cfg = rustls::ServerConfig::builder_with_provider(provider)
        .with_safe_default_protocol_versions()
        .expect("protocol versions")
        .with_no_client_auth()
        .with_single_cert(leaf.chain.clone(), leaf.key())
        .expect("server cert");
    if !tickets {
        cfg.send_tls13_tickets = 0;
    }
    let cfg = Arc::new(cfg);
    listen(move |i, tcp| {
        let Ok(conn) = rustls::ServerConnection::new(cfg.clone()) else {
            return;
        };
        let mut s = rustls::StreamOwned::new(conn, tcp);
        script(i, &mut s);
    })
}

/// Serves raw TCP (no TLS) with `script(index, tcp)`. The connection closes when it returns.
pub fn serve_raw(script: impl Fn(usize, &mut TcpStream) + Send + Sync + 'static) -> Server {
    listen(move |i, mut tcp| script(i, &mut tcp))
}

/// Accepts on 127.0.0.1:0, handing each connection to `script` in its own thread.
fn listen(script: impl Fn(usize, TcpStream) + Send + Sync + 'static) -> Server {
    let l = TcpListener::bind("127.0.0.1:0").expect("bind loopback");
    let port = l.local_addr().expect("local addr").port();
    let conns = Arc::new(AtomicUsize::new(0));
    let count = conns.clone();
    let script = Arc::new(script);
    std::thread::spawn(move || {
        for tcp in l.incoming() {
            let Ok(tcp) = tcp else { continue };
            let i = count.fetch_add(1, Ordering::SeqCst);
            let script = script.clone();
            std::thread::spawn(move || script(i, tcp));
        }
    });
    Server { port, conns }
}

/// A non-TLS peer: answers with a plain HTTP response and closes.
pub fn plain() -> Server {
    serve_raw(|_, tcp| {
        let _ = tcp.write_all(b"HTTP/1.1 400 Bad Request\r\nContent-Length: 0\r\n\r\n");
        // Half-close, then drain what the client sends, so closing doesn't reset the connection
        // before the client has read the response.
        let _ = tcp.shutdown(Shutdown::Write);
        drain(tcp);
    })
}

/// A peer that accepts TCP and never sends anything, until the client goes away.
pub fn silent() -> Server {
    serve_raw(|_, tcp| {
        let _ = tcp.set_read_timeout(None);
        let mut b = [0u8; 4096];
        while matches!(tcp.read(&mut b), Ok(n) if n > 0) {}
    })
}

fn drain(tcp: &mut TcpStream) {
    let _ = tcp.set_read_timeout(Some(Duration::from_secs(10)));
    let mut b = [0u8; 4096];
    while matches!(tcp.read(&mut b), Ok(n) if n > 0) {}
}

fn run_mode(mode: Mode, s: &mut TlsStream) {
    let mut b = [0u8; 16384];
    match mode {
        Mode::Echo => loop {
            match s.read(&mut b) {
                Ok(0) => {
                    // The peer's close_notify: answer with ours.
                    s.conn.send_close_notify();
                    let _ = s.flush();
                    return;
                }
                Ok(n) => {
                    if s.write_all(&b[..n]).and_then(|_| s.flush()).is_err() {
                        return;
                    }
                }
                Err(_) => return,
            }
        },
        Mode::Truncate => {
            let mut five = [0u8; 5];
            if s.read_exact(&mut five).is_err() {
                return;
            }
            if s.write_all(&five).and_then(|_| s.flush()).is_err() {
                return;
            }
            // TCP close without close_notify.
            let _ = s.sock.shutdown(Shutdown::Both);
        }
        Mode::Mute => while matches!(s.read(&mut b), Ok(n) if n > 0) {},
        Mode::Plain | Mode::Silent => unreachable!("raw modes are served by serve_raw"),
    }
}

/// What a TLS server script saw end the stream: `"close_notify"`, or the error kind it got.
pub fn how_it_ended(s: &mut TlsStream) -> String {
    let mut b = [0u8; 4096];
    loop {
        match s.read(&mut b) {
            Ok(0) => return "close_notify".into(),
            Ok(_) => {}
            Err(e) => return format!("{:?}", e.kind()),
        }
    }
}

/// Finishes a server's side of the handshake (and sends what it queued after it).
pub fn finish_handshake(s: &mut TlsStream) -> bool {
    while s.conn.is_handshaking() {
        if s.conn.complete_io(&mut s.sock).is_err() {
            return false;
        }
    }
    // Not `complete_io` again: with nothing left to write it would wait to read.
    while s.conn.wants_write() {
        if s.conn.write_tls(&mut s.sock).is_err() {
            return false;
        }
    }
    true
}

/// A channel the test reads and a server script writes, by way of a Mutex (scripts are Sync).
fn report() -> (Mutex<mpsc::Sender<String>>, mpsc::Receiver<String>) {
    let (tx, rx) = mpsc::channel();
    (Mutex::new(tx), rx)
}

/// A quiet server (`serve_quiet`: no session tickets) that reports how each connection ended
/// (`how_it_ended`).
pub fn reporting(leaf: &Leaf) -> (u16, mpsc::Receiver<String>) {
    let (tx, rx) = report();
    let srv = serve_quiet(leaf, move |_, s| {
        let end = how_it_ended(s);
        let _ = tx.lock().unwrap().send(end);
    });
    (srv.port, rx)
}

/// A raw server that never answers and reports when its client goes away: `"eof"` or the
/// error kind.
pub fn silent_reporting() -> (u16, mpsc::Receiver<String>) {
    let (tx, rx) = report();
    let srv = serve_raw(move |_, tcp| {
        let mut b = [0u8; 4096];
        let end = loop {
            match tcp.read(&mut b) {
                Ok(0) => break "eof".to_string(),
                Ok(_) => {}
                Err(e) => break format!("{:?}", e.kind()),
            }
        };
        let _ = tx.lock().unwrap().send(end);
    });
    (srv.port, rx)
}

/// How long a `stalling` server reads nothing after the handshake.
pub const STALL: Duration = Duration::from_secs(1);

/// A quiet server that finishes the handshake, reads nothing for `STALL`, then reads to the end
/// and reports `"END N SHAPE"`: how it ended, how many bytes came, and whether they were `a`s
/// then a 2.
pub fn stalling(leaf: &Leaf) -> (u16, mpsc::Receiver<String>) {
    let (tx, rx) = report();
    let srv = serve_quiet(leaf, move |_, s| {
        if !finish_handshake(s) {
            return;
        }
        std::thread::sleep(STALL);
        let (mut n, mut shape) = (0usize, true);
        let mut b = vec![0u8; 65536];
        let mut last = 0u8;
        let end = loop {
            match s.read(&mut b) {
                Ok(0) => break "close_notify".to_string(),
                Ok(k) => {
                    if last != 0 && last != b'a' {
                        shape = false;
                    }
                    shape &= b[..k - 1].iter().all(|&x| x == b'a');
                    last = b[k - 1];
                    n += k;
                }
                Err(e) => break format!("{:?}", e.kind()),
            }
        };
        let _ = tx
            .lock()
            .unwrap()
            .send(format!("{end} {n} {}", shape && last == 2));
    });
    (srv.port, rx)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_leaf_is_signed_and_the_ca_is_pem() {
        let ca = Ca::new("alang test CA");
        assert!(ca.pem.starts_with("-----BEGIN CERTIFICATE-----"));
        assert!(!ca.pem_literal().contains('\n'));
        let leaf = ca.leaf(&["localhost", "127.0.0.1"], Validity::Good);
        assert_eq!(leaf.chain.len(), 1);
        assert!(!leaf.der().is_empty());
    }

    #[test]
    fn a_raw_server_counts_connections() {
        let srv = serve_raw(|_, tcp| {
            let _ = tcp.write_all(b"hi");
        });
        let mut b = Vec::new();
        TcpStream::connect(("127.0.0.1", srv.port))
            .unwrap()
            .read_to_end(&mut b)
            .unwrap();
        assert_eq!(b, b"hi");
        assert_eq!(srv.conns.load(Ordering::SeqCst), 1);
    }

    #[test]
    fn plain_answers_http() {
        let srv = plain();
        let mut tcp = TcpStream::connect(("127.0.0.1", srv.port)).unwrap();
        let mut b = Vec::new();
        tcp.read_to_end(&mut b).unwrap();
        assert!(b.starts_with(b"HTTP/1.1 400"));
    }
}
