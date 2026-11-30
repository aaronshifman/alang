//! alang's TLS client (N6): a sans-IO wrapper around a rustls `ClientConnection` with the
//! platform verifier. It never does IO: the caller feeds in ciphertext from its socket, sends
//! what `outgoing` hands out, and reads and writes plaintext. So N4's sockets, poller,
//! cancellation and leak count stay in charge (plan A2, A12).
//!
//! The interpreter uses `Client` directly; the native runtime uses the same `Client` through the
//! C ABI behind the `capi` feature, so the two backends can't drift.

use std::collections::VecDeque;
use std::io::{self, Read, Write};
use std::sync::{Arc, Mutex, OnceLock};

use rustls::client::ClientConnection;
use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{CertificateDer, ServerName};
use rustls::{ClientConfig, Error};

#[cfg(feature = "capi")]
pub mod capi;
mod der;
mod verify;

pub use der::validity;
pub use verify::classify;

/// Why a connection failed to set up or to handshake (spec §4.1, plan A3 and A5). The strings
/// are rustls's text without the `invalid peer certificate: ` prefix.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TlsFail {
    BadCert(String),
    NameMismatch(String),
    Expired,
    UntrustedRoot,
    Handshake(String),
}

impl TlsFail {
    /// The C ABI's error kind (A2): 1 BadCert, 2 NameMismatch, 3 Expired, 4 UntrustedRoot,
    /// 5 Handshake.
    pub fn kind(&self) -> i32 {
        match self {
            TlsFail::BadCert(_) => 1,
            TlsFail::NameMismatch(_) => 2,
            TlsFail::Expired => 3,
            TlsFail::UntrustedRoot => 4,
            TlsFail::Handshake(_) => 5,
        }
    }

    /// The message, or "" for the cases that carry none.
    pub fn text(&self) -> &str {
        match self {
            TlsFail::BadCert(m) | TlsFail::NameMismatch(m) | TlsFail::Handshake(m) => m,
            TlsFail::Expired | TlsFail::UntrustedRoot => "",
        }
    }

    /// The message for a failure after the handshake, what follows `tls: ` in
    /// `(NetOther "tls: …")` (A6). The interpreter and the C ABI's kind 6 both use it.
    pub fn late_text(&self) -> &str {
        match self {
            TlsFail::Expired => "certificate expired",
            TlsFail::UntrustedRoot => "untrusted root",
            f => f.text(),
        }
    }
}

/// What `Client::read` found.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Got {
    /// This many plaintext bytes were copied out.
    Data(usize),
    /// Nothing yet: feed more ciphertext.
    Again,
    /// The peer's close_notify: a clean end of stream.
    CloseNotify,
    /// The transport ended without close_notify (A6: `Reset`).
    Truncated,
    /// The connection failed; `failure()` says why.
    Failed,
}

/// Two caps. Unprocessed incoming ciphertext held in `Client` beyond this stops `wants_input`.
/// And it's rustls's `set_buffer_limit`: before the handshake ends that caps the plaintext
/// queued for sending (`sendable_plaintext`), and after it the encrypted output not yet taken
/// by `outgoing` (`sendable_tls`), so `write` accepts less, or 0, once it's reached.
const LIMIT: usize = 64 * 1024;

/// A TLS client connection, without IO.
pub struct Client {
    conn: ClientConnection,
    /// Ciphertext to send; `out[out_off..]` is still unsent.
    out: Vec<u8>,
    out_off: usize,
    /// Ciphertext fed in; `inbuf[in_off..]` is what rustls hasn't taken yet.
    inbuf: Vec<u8>,
    in_off: usize,
    /// The transport reported EOF; `eof_given` once rustls has been told.
    eof: bool,
    eof_given: bool,
    /// The first failure; sticky.
    failed: Option<TlsFail>,
    handshook: bool,
    closed: bool,
    /// (version, ALPN), cached at the handshake's end (A20).
    info: (String, String),
}

impl Client {
    /// A client for `name` (a DNS name or an IP address), trusting the OS store plus the
    /// certificates in `extra_ca` (PEM), offering `alpn`. Fails before any byte is sent (A5).
    pub fn new(name: &str, extra_ca: Option<&[u8]>, alpn: &[&[u8]]) -> Result<Client, TlsFail> {
        let sn = ServerName::try_from(name.to_string())
            .map_err(|_| TlsFail::Handshake(format!("invalid server name `{name}`")))?;
        let cfg = config(extra_ca, alpn)?;
        let mut conn = ClientConnection::new(cfg, sn).map_err(|e| classify(&e))?;
        conn.set_buffer_limit(Some(LIMIT));
        Ok(Client {
            conn,
            out: Vec::new(),
            out_off: 0,
            inbuf: Vec::new(),
            in_off: 0,
            eof: false,
            eof_given: false,
            failed: None,
            handshook: false,
            closed: false,
            info: (String::new(), String::new()),
        })
    }

    /// Ciphertext from the transport; an empty `b` is the transport's EOF. Reports the
    /// connection's failure, now or from before.
    pub fn feed(&mut self, b: &[u8]) -> Result<(), TlsFail> {
        if let Some(f) = &self.failed {
            return Err(f.clone());
        }
        if b.is_empty() {
            self.eof = true;
        } else if !self.eof {
            if self.in_off > 0 && self.in_off * 2 >= self.inbuf.len() {
                self.inbuf.drain(..self.in_off);
                self.in_off = 0;
            }
            self.inbuf.extend_from_slice(b);
        }
        self.pump()
    }

    /// Hands what it can of `inbuf` to rustls, then the EOF once `inbuf` is empty.
    fn pump(&mut self) -> Result<(), TlsFail> {
        if let Some(f) = &self.failed {
            return Err(f.clone());
        }
        while self.pending() > 0 {
            let mut rd = &self.inbuf[self.in_off..];
            match self.conn.read_tls(&mut rd) {
                Ok(n) if n > 0 => {
                    self.in_off += n;
                    if self.in_off == self.inbuf.len() {
                        self.inbuf.clear();
                        self.in_off = 0;
                    }
                }
                // Full: rustls takes more once the plaintext it holds is read.
                _ => break,
            }
            self.process()?;
        }
        if self.eof && !self.eof_given && self.pending() == 0 {
            // rustls refuses even the EOF while its received plaintext is full, without
            // recording it; then `read` retries once the plaintext has been drained.
            if self.conn.read_tls(&mut io::empty()).is_err() {
                return Ok(());
            }
            self.eof_given = true;
            self.process()?;
            if self.conn.is_handshaking() {
                return self.fail(TlsFail::Handshake(
                    "connection closed during the handshake".into(),
                ));
            }
        }
        Ok(())
    }

    /// Bytes of `inbuf` rustls hasn't taken.
    fn pending(&self) -> usize {
        self.inbuf.len() - self.in_off
    }

    fn process(&mut self) -> Result<(), TlsFail> {
        let r = self.conn.process_new_packets();
        // One read may hold the server's Finished and then a bad record: the handshake still
        // ended, so note it (and cache `info`, A20) whether or not the call failed.
        if !self.handshook && !self.conn.is_handshaking() {
            self.handshook = true;
            self.info = self.read_info();
        }
        match r {
            Ok(_) => Ok(()),
            Err(e) => self.fail(classify(&e)),
        }
    }

    fn fail(&mut self, f: TlsFail) -> Result<(), TlsFail> {
        self.failed = Some(f.clone());
        Err(f)
    }

    /// Ciphertext to send, borrowed until the next call. Report what was sent with `sent`.
    pub fn outgoing(&mut self) -> &[u8] {
        if self.out_off >= self.out.len() {
            self.out.clear();
            self.out_off = 0;
            while self.conn.wants_write() {
                match self.conn.write_tls(&mut self.out) {
                    Ok(n) if n > 0 => {}
                    _ => break,
                }
            }
        }
        &self.out[self.out_off..]
    }

    /// `n` bytes of `outgoing()` were sent.
    pub fn sent(&mut self, n: usize) {
        self.out_off = (self.out_off + n).min(self.out.len());
    }

    /// rustls wants more ciphertext, and there's room for it.
    pub fn wants_input(&self) -> bool {
        self.conn.wants_read() && self.pending() < LIMIT && self.failed.is_none() && !self.eof
    }

    /// There's ciphertext to send.
    pub fn has_output(&self) -> bool {
        self.out_off < self.out.len() || self.conn.wants_write()
    }

    pub fn handshaking(&self) -> bool {
        self.conn.is_handshaking()
    }

    /// The handshake completed at some point, even if the connection failed afterwards. This is
    /// the one test for "a failure after the handshake": the C ABI's error kind 6 (A2), and the
    /// builtins' choice between a `TlsError` (handshake) and `NetOther "tls: …"` (A6).
    pub fn handshook(&self) -> bool {
        self.handshook
    }

    /// Plaintext out. An empty `buf` gives `Again`.
    pub fn read(&mut self, buf: &mut [u8]) -> Got {
        if self.failed.is_some() {
            return Got::Failed;
        }
        if buf.is_empty() {
            return Got::Again;
        }
        loop {
            match self.conn.reader().read(buf) {
                Ok(0) => return Got::CloseNotify,
                Ok(n) => return Got::Data(n),
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    // rustls may have refused some of `inbuf` while its plaintext was full.
                    let before = (self.pending(), self.eof_given);
                    if self.pump().is_err() {
                        return Got::Failed;
                    }
                    if (self.pending(), self.eof_given) == before {
                        return Got::Again;
                    }
                }
                Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return Got::Truncated,
                Err(e) => {
                    self.failed = Some(TlsFail::Handshake(e.to_string()));
                    return Got::Failed;
                }
            }
        }
    }

    /// Plaintext in; returns how much rustls accepted: `Ok(0)` only when its buffer is full
    /// (send `outgoing()` and retry). The connection's failure is `Err`, and so is a write
    /// after `close` (`Handshake("write after close")`, which doesn't fail the connection).
    pub fn write(&mut self, b: &[u8]) -> Result<usize, TlsFail> {
        if let Some(f) = &self.failed {
            return Err(f.clone());
        }
        if self.closed {
            return Err(TlsFail::Handshake("write after close".into()));
        }
        Ok(self.conn.writer().write(b).unwrap_or(0))
    }

    /// Queues close_notify (once).
    pub fn close(&mut self) {
        if !self.closed {
            self.closed = true;
            self.conn.send_close_notify();
        }
    }

    /// (version, ALPN) from the handshake: `"TLSv1.3"` or `"TLSv1.2"`, and the negotiated
    /// protocol or `""` (A20). Both are `""` before the handshake ends.
    pub fn info(&self) -> (&str, &str) {
        (&self.info.0, &self.info.1)
    }

    fn read_info(&self) -> (String, String) {
        let v = match self.conn.protocol_version() {
            Some(rustls::ProtocolVersion::TLSv1_3) => "TLSv1.3".to_string(),
            Some(rustls::ProtocolVersion::TLSv1_2) => "TLSv1.2".to_string(),
            Some(p) => format!("{p:?}"),
            None => String::new(),
        };
        let a = self
            .conn
            .alpn_protocol()
            .map(|a| String::from_utf8_lossy(a).into_owned())
            .unwrap_or_default();
        (v, a)
    }

    /// The connection's failure, if it has failed.
    pub fn failure(&self) -> Option<&TlsFail> {
        self.failed.as_ref()
    }
}

fn provider() -> Arc<rustls::crypto::CryptoProvider> {
    static P: OnceLock<Arc<rustls::crypto::CryptoProvider>> = OnceLock::new();
    P.get_or_init(|| Arc::new(rustls::crypto::ring::default_provider()))
        .clone()
}

type Alpn = Vec<Vec<u8>>;
/// (PEM bytes, ALPN list, config).
type ExtraEntry = (Vec<u8>, Alpn, Arc<ClientConfig>);

/// Configs without an extra CA, by ALPN list. Only successes are kept, so a failure (no system
/// CA certificates) is retried next time. The build, and so the retry, runs under the lock: one
/// caller parses the system CA files while the others wait for its result.
static PLAIN: Mutex<Vec<(Alpn, Arc<ClientConfig>)>> = Mutex::new(Vec::new());
/// Configs with an extra CA, by exact PEM bytes and ALPN list; the oldest is evicted.
static EXTRA: Mutex<VecDeque<ExtraEntry>> = Mutex::new(VecDeque::new());
const EXTRA_CAP: usize = 16;

/// The client config for `extra_ca` and `alpn`, cached (A17): building the verifier on Linux
/// parses every system CA file.
pub fn config(extra_ca: Option<&[u8]>, alpn: &[&[u8]]) -> Result<Arc<ClientConfig>, TlsFail> {
    let key: Alpn = alpn.iter().map(|p| p.to_vec()).collect();
    match extra_ca {
        None => {
            let mut m = PLAIN.lock().unwrap_or_else(|e| e.into_inner());
            if let Some((_, c)) = m.iter().find(|(a, _)| *a == key) {
                return Ok(c.clone());
            }
            let c = build(None, &key)?;
            m.push((key, c.clone()));
            Ok(c)
        }
        Some(pem) => {
            // Built under the lock too, like PLAIN.
            let mut m = EXTRA.lock().unwrap_or_else(|e| e.into_inner());
            if let Some((_, _, c)) = m.iter().find(|(p, a, _)| p == pem && *a == key) {
                return Ok(c.clone());
            }
            let c = build(Some(pem), &key)?;
            if m.len() >= EXTRA_CAP {
                m.pop_front();
            }
            m.push_back((pem.to_vec(), key, c.clone()));
            Ok(c)
        }
    }
}

fn build(extra_ca: Option<&[u8]>, alpn: &Alpn) -> Result<Arc<ClientConfig>, TlsFail> {
    let verifier = match extra_ca {
        None => rustls_platform_verifier::Verifier::new(provider()),
        Some(pem) => {
            let roots = CertificateDer::pem_slice_iter(pem)
                .collect::<Result<Vec<_>, _>>()
                .map_err(|e| TlsFail::BadCert(format!("extra-ca: {e}")))?;
            if roots.is_empty() {
                return Err(TlsFail::BadCert(
                    "extra-ca: no certificate in the PEM".into(),
                ));
            }
            rustls_platform_verifier::Verifier::new_with_extra_roots(roots, provider())
        }
    }
    .map_err(|e| match &e {
        Error::General(m) if m.contains("No CA certificates") => {
            TlsFail::Handshake("no CA certificates were found in the system trust store".into())
        }
        _ => classify(&e),
    })?;
    // `dangerous()` only plugs in our wrapper around the platform verifier; verification is
    // never weakened.
    let mut c = ClientConfig::builder_with_provider(provider())
        .with_safe_default_protocol_versions()
        .map_err(|e| classify(&e))?
        .dangerous()
        .with_custom_certificate_verifier(Arc::new(verify::Classified(verifier)))
        .with_no_client_auth();
    c.alpn_protocols = alpn.clone();
    Ok(Arc::new(c))
}
