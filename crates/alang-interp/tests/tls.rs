//! N6 TLS builtins in the interpreter, against the test PKI over loopback (plan Task 3).
#![allow(clippy::result_large_err)]

use std::io::{Read, Write};
use std::sync::Mutex;
use std::sync::mpsc;
use std::time::{Duration, Instant};

use alang_interp::{Config, EvalOutcome, eval};
use alang_store::Codebase;
use alang_tls_testkit::{Ca, Eku, Leaf, Mode, Validity, serve, serve_quiet, serve_raw, serve_with};

fn cfg(seed: u64) -> Config {
    Config {
        seed,
        timeout: Duration::from_secs(20),
        check_leaks: true,
        no_reuse: true,
        ..Config::default()
    }
}

fn value_with(defs: &str, src: &str, seed: u64) -> String {
    let mut c = Codebase::open_in_memory().unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    }
    match eval(&c, src, &cfg(seed))
        .unwrap_or_else(|ds| panic!("{src}: {ds:#?}"))
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{src}: {o:?}"),
    }
}

fn fault_with(defs: &str, src: &str) -> String {
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    match eval(&c, src, &cfg(0)) {
        Err(ds) => ds[0].code.clone(),
        Ok(e) => panic!("{src}: {:?}", e.outcome),
    }
}

/// Definitions every test uses: ok, connect to 127.0.0.1:PORT, then tls-connect as NAME with CA.
fn defs(port: u16, ca: &Ca) -> String {
    format!(
        "(def ok (fn (r) (match r ((Ok x) x) ((Err e) (panic \"err\")))))\n\
         (def ca (Some (string->bytes \"{}\")))\n\
         (def dial (fn (name) (tls-connect name ca (ok (tcp-connect \"127.0.0.1\" {port})))))\n\
         (def read-all (fn (t acc) (match (tls-read 4096 t) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok acc) (read-all t (bytes-append acc b)))))))\n\
         (def read-n (fn (t n acc) (if (>= (bytes-length acc) n) (Ok acc) (match (tls-read 65536 t) ((Err e) (Err e)) ((Ok b) (if (eq (bytes-length b) 0) (Ok acc) (read-n t n (bytes-append acc b))))))))\n\
         (def dbl (fn (b n) (if (eq n 0) b (dbl (bytes-append b b) (- n 1)))))\n",
        ca.pem_literal()
    )
}

fn good_leaf(ca: &Ca) -> Leaf {
    ca.leaf(&["localhost", "127.0.0.1"], Validity::Good)
}

/// `src` under every seed, against `port` and `ca`.
fn seeds(port: u16, ca: &Ca, src: &str, want: &str) {
    let d = defs(port, ca);
    for seed in 0..5 {
        assert_eq!(value_with(&d, src, seed), want, "seed {seed}: {src}");
    }
}

/// A channel the test reads and a server script writes, by way of a Mutex (scripts are Sync).
fn report() -> (Mutex<mpsc::Sender<String>>, mpsc::Receiver<String>) {
    let (tx, rx) = mpsc::channel();
    (Mutex::new(tx), rx)
}

/// What a TLS server script saw end the stream: close_notify, or the error it got.
fn how_it_ended(s: &mut alang_tls_testkit::TlsStream) -> String {
    let mut b = [0u8; 4096];
    loop {
        match s.read(&mut b) {
            Ok(0) => return "close_notify".into(),
            Ok(_) => {}
            Err(e) => return format!("{:?}", e.kind()),
        }
    }
}

// 1
#[test]
fn handshake_then_echo() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    for name in ["localhost", "127.0.0.1"] {
        seeds(
            srv.port,
            &ca,
            &format!(
                "(let ((t (ok (dial \"{name}\"))) (w (ok (tls-write #x\"68656c6c6f\" t))) (r (tls-read 5 t))) (Pair r (tls-info t)))"
            ),
            "(Pair (Ok #x\"68656c6c6f\") (Pair \"TLSv1.3\" \"\"))",
        );
    }
}

// 2
#[test]
fn each_tls_error() {
    let ca = Ca::new("alang test CA");
    let leaf = good_leaf(&ca);
    let one = |port: u16, ca: &Ca, src: &str| value_with(&defs(port, ca), src, 0);

    let srv = serve(&leaf, Mode::Echo);
    let v = one(srv.port, &ca, "(dial \"other.example\")");
    assert!(v.starts_with("(Err (NameMismatch \""), "{v}");

    let expired = serve(&ca.leaf(&["localhost"], Validity::Expired), Mode::Echo);
    assert_eq!(
        one(expired.port, &ca, "(dial \"localhost\")"),
        "(Err (Expired))"
    );

    let other = Ca::new("another CA");
    let foreign = serve(&good_leaf(&other), Mode::Echo);
    assert_eq!(
        one(foreign.port, &ca, "(dial \"localhost\")"),
        "(Err (UntrustedRoot))"
    );

    let client_auth = serve(
        &ca.leaf_eku(&["localhost"], Validity::Good, Eku::ClientAuth),
        Mode::Echo,
    );
    let v = one(client_auth.port, &ca, "(dial \"localhost\")");
    assert!(v.starts_with("(Err (BadCert \""), "{v}");

    let plain = serve(&leaf, Mode::Plain);
    let v = one(plain.port, &ca, "(dial \"localhost\")");
    assert!(v.starts_with("(Err (Handshake \""), "{v}");

    // A Conn already closed: the TlsError wraps the NetError.
    assert_eq!(
        one(
            srv.port,
            &ca,
            &format!(
                "(let ((c (ok (tcp-connect \"127.0.0.1\" {}))) (x (tcp-close c))) (tls-connect \"localhost\" ca c))",
                srv.port
            )
        ),
        "(Err (TlsNet (Closed)))"
    );
}

// 3
#[test]
fn setup_failures() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let d = defs(srv.port, &ca);
    let conn = format!("(ok (tcp-connect \"127.0.0.1\" {}))", srv.port);
    let v = value_with(
        &d,
        &format!("(tls-connect \"localhost\" (Some #x\"00\") {conn})"),
        0,
    );
    assert!(v.starts_with("(Err (BadCert \"extra-ca: "), "{v}");
    assert_eq!(
        value_with(&d, "(dial \"\")", 0),
        "(Err (Handshake \"invalid server name ``\"))"
    );
    // A setup failure closes the Conn it took.
    assert_eq!(
        value_with(
            &d,
            &format!("(let ((c {conn}) (t (tls-connect \"\" ca c))) (tcp-write #x\"01\" c))"),
            0
        ),
        "(Err (Closed))"
    );
}

// 4
#[test]
fn truncation_is_reset_and_close_notify_is_eof() {
    let ca = Ca::new("alang test CA");
    let leaf = good_leaf(&ca);
    let trunc = serve(&leaf, Mode::Truncate);
    seeds(
        trunc.port,
        &ca,
        "(let ((t (ok (dial \"localhost\"))) (w (ok (tls-write #x\"68656c6c6f\" t))) (r (tls-read 5 t))) (Pair r (tls-read 5 t)))",
        "(Pair (Ok #x\"68656c6c6f\") (Err (Reset)))",
    );
    // Echo five bytes, then close_notify, then wait for the client to go.
    let notify = serve_with(&leaf, |_, s| {
        let mut five = [0u8; 5];
        if s.read_exact(&mut five).is_err() || s.write_all(&five).is_err() {
            return;
        }
        s.conn.send_close_notify();
        let _ = s.flush();
        let _ = how_it_ended(s);
    });
    seeds(
        notify.port,
        &ca,
        "(let ((t (ok (dial \"localhost\"))) (w (ok (tls-write #x\"68656c6c6f\" t)))) (read-all t #x\"\"))",
        "(Ok #x\"68656c6c6f\")",
    );
}

/// A raw server that never answers and reports when its client goes away.
fn silent_reporting() -> (u16, mpsc::Receiver<String>) {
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

// 5
#[test]
fn cancelling_a_parked_handshake_frees_its_socket() {
    let ca = Ca::new("alang test CA");
    for seed in 0..5 {
        let (port, rx) = silent_reporting();
        assert_eq!(
            value_with(
                &defs(port, &ca),
                "(timeout 100 (fn () (dial \"localhost\")))",
                seed
            ),
            "(None)",
            "seed {seed}"
        );
        let end = rx.recv_timeout(Duration::from_secs(2));
        assert!(end.is_ok(), "seed {seed}: the socket stayed open");
    }
}

// 6
#[test]
fn cancelling_a_parked_read_leaves_the_tls_conn_usable() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Mute);
    seeds(
        srv.port,
        &ca,
        "(let ((t (ok (dial \"localhost\"))) (r (timeout 100 (fn () (tls-read 10 t)))) (w (tls-write #x\"01\" t))) (Pair r w))",
        "(Pair (None) (Ok unit))",
    );
}

// 7
#[test]
fn a_timeout_around_a_handshake_follows_real_time() {
    let ca = Ca::new("alang test CA");
    for seed in 0..5 {
        let (port, _rx) = silent_reporting();
        let start = Instant::now();
        assert_eq!(
            value_with(
                &defs(port, &ca),
                "(timeout 300 (fn () (dial \"localhost\")))",
                seed
            ),
            "(None)",
            "seed {seed}"
        );
        let took = start.elapsed();
        assert!(
            took >= Duration::from_millis(250) && took < Duration::from_secs(5),
            "seed {seed}: {took:?}"
        );
    }
}

// 8
#[test]
fn a_second_reader_is_busy_but_a_writer_is_not() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Mute);
    seeds(
        srv.port,
        &ca,
        "(scope (fn (s) (let ((t (ok (dial \"localhost\"))) (a (spawn (fn () (tls-read 10 t)) s)) (u (sleep 50)) (b (tls-read 10 t)) (w (tls-write #x\"01\" t)) (x (tls-close t))) (Pair b (Pair w (await a))))))",
        "(Pair (Err (Busy)) (Pair (Ok unit) (Err (Closed))))",
    );
}

// 9
#[test]
fn closing_under_a_parked_read_says_closed() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Mute);
    seeds(
        srv.port,
        &ca,
        "(scope (fn (s) (let ((t (ok (dial \"localhost\"))) (a (spawn (fn () (tls-read 10 t)) s)) (u (sleep 50)) (x (tls-close t)) (r (await a)) (w (tls-write #x\"01\" t)) (y (tls-close t))) (Pair r w))))",
        "(Pair (Err (Closed)) (Err (Closed)))",
    );
}

// 10 and 15
/// A quiet server (no session tickets) that reports how each connection ended.
fn reporting(leaf: &Leaf) -> (u16, mpsc::Receiver<String>) {
    let (tx, rx) = report();
    let srv = serve_quiet(leaf, move |_, s| {
        let end = how_it_ended(s);
        let _ = tx.lock().unwrap().send(end);
    });
    (srv.port, rx)
}

#[test]
fn dropping_a_tls_conn_sends_close_notify() {
    let ca = Ca::new("alang test CA");
    let leaf = good_leaf(&ca);
    for seed in 0..5 {
        let (port, rx) = reporting(&leaf);
        assert_eq!(
            value_with(
                &defs(port, &ca),
                "(let ((t (ok (dial \"localhost\")))) unit)",
                seed
            ),
            "unit"
        );
        let end = rx.recv_timeout(Duration::from_secs(2));
        assert_eq!(end.as_deref(), Ok("close_notify"), "seed {seed}");
    }
}

#[test]
fn closing_a_tls_conn_sends_close_notify() {
    let ca = Ca::new("alang test CA");
    let (port, rx) = reporting(&good_leaf(&ca));
    assert_eq!(
        value_with(
            &defs(port, &ca),
            "(let ((t (ok (dial \"localhost\"))) (x (tls-close t)) (y (tls-close t))) (tls-info t))",
            0
        ),
        "(Pair \"TLSv1.3\" \"\")"
    );
    let end = rx.recv_timeout(Duration::from_secs(2));
    assert_eq!(end.as_deref(), Ok("close_notify"));
}

// 11
#[test]
fn the_conn_is_closed_after_tls_connect_but_keeps_its_addresses() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let p = srv.port;
    seeds(
        p,
        &ca,
        &format!(
            "(let ((c (ok (tcp-connect \"127.0.0.1\" {p}))) (t (ok (tls-connect \"localhost\" ca c))) (r (tcp-read 1 c)) (w (tcp-write #x\"01\" c))) (Pair (Pair r w) (match (conn-addrs c) ((Pair l (Pair h n)) n))))"
        ),
        &format!("(Pair (Pair (Err (Closed)) (Err (Closed))) {p})"),
    );
}

// 12
#[test]
fn tls_connect_on_a_busy_conn_is_busy_and_leaves_it() {
    // Raw TCP: answers each byte it gets with `x`.
    let srv = serve_raw(|_, tcp| {
        let mut b = [0u8; 1];
        while matches!(tcp.read(&mut b), Ok(1)) {
            if tcp.write_all(b"x").is_err() {
                return;
            }
        }
    });
    let ca = Ca::new("alang test CA");
    let p = srv.port;
    seeds(
        p,
        &ca,
        &format!(
            "(scope (fn (s) (let ((c (ok (tcp-connect \"127.0.0.1\" {p}))) (a (spawn (fn () (tcp-read 1 c)) s)) (u (sleep 50)) (t (tls-connect \"localhost\" ca c)) (w (tcp-write #x\"01\" c))) (Pair (match t ((Ok x) \"connected\") ((Err e) (show e))) (Pair w (await a))))))"
        ),
        "(Pair \"(TlsNet (Busy))\" (Pair (Ok unit) (Ok #x\"78\")))",
    );
}

// 13
#[test]
fn bad_read_sizes_fault() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let d = defs(srv.port, &ca);
    for n in ["0", "1048577"] {
        assert_eq!(
            fault_with(
                &d,
                &format!("(let ((t (ok (dial \"localhost\")))) (tls-read {n} t))")
            ),
            "net.bad_size",
            "{n}"
        );
    }
}

// 14
#[test]
fn eval_shows_a_tls_conn_and_show_refuses_it() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    let d = defs(srv.port, &ca);
    let v = value_with(&d, "(dial \"localhost\")", 0);
    assert!(
        v.starts_with("(Ok <tls 127.0.0.1:")
            && v.ends_with(&format!(" -> 127.0.0.1:{} (localhost)>)", srv.port)),
        "{v}"
    );
    let mut c = Codebase::open_in_memory().unwrap();
    c.define(&d).unwrap();
    let ds = eval(
        &c,
        "(match (dial \"localhost\") ((Ok t) (show t)) ((Err e) \"\"))",
        &cfg(0),
    )
    .unwrap_err();
    assert!(ds[0].code.starts_with("type."), "{ds:#?}");
}

// 15
#[test]
fn tls_sockets_close_when_the_eval_ends() {
    let ca = Ca::new("alang test CA");
    let (port, rx) = reporting(&good_leaf(&ca));
    let v = value_with(&defs(port, &ca), "(dial \"localhost\")", 0);
    assert!(v.starts_with("(Ok <tls "), "{v}");
    let end = rx.recv_timeout(Duration::from_secs(2));
    assert_eq!(end.as_deref(), Ok("close_notify"));
}

// 16
#[test]
fn a_large_write_parks_and_comes_back_whole() {
    let ca = Ca::new("alang test CA");
    let srv = serve(&good_leaf(&ca), Mode::Echo);
    seeds(
        srv.port,
        &ca,
        "(scope (fn (s) (let ((t (ok (dial \"localhost\"))) (big (dbl #x\"61\" 20)) (r (spawn (fn () (read-n t 1048576 #x\"\")) s)) (w (tls-write big t)) (got (ok (await r)))) (Pair w (Pair (bytes-length got) (eq got big))))))",
        "(Pair (Ok unit) (Pair 1048576 true))",
    );
}

/// The one test that reaches the internet; opt in with `--ignored`.
#[test]
#[ignore]
fn a_public_host_verifies_against_the_os_store() {
    let src = "(match (tcp-connect \"example.com\" 443) ((Err e) (show e)) ((Ok c) (match (tls-connect \"example.com\" (None) c) ((Err e) (show e)) ((Ok t) (match (tls-info t) ((Pair v a) v))))))";
    let c = Codebase::open_in_memory().unwrap();
    let v = match eval(&c, src, &cfg(0)).unwrap().outcome {
        EvalOutcome::Value(v) => v,
        o => panic!("{o:?}"),
    };
    assert!(v == "\"TLSv1.3\"" || v == "\"TLSv1.2\"", "{v}");
}

/// Finishes a server's side of the handshake (and sends what it queued after it).
fn finish_handshake(s: &mut alang_tls_testkit::TlsStream) -> bool {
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

/// An application-data record no key decrypts.
const GARBAGE: &[u8] = b"\x17\x03\x03\x00\x20aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

/// A6: a TLS failure after the handshake is `(NetOther "tls: …")`, the same on every later
/// read and write.
#[test]
fn a_failure_after_the_handshake_is_a_sticky_net_other() {
    let ca = Ca::new("alang test CA");
    let leaf = good_leaf(&ca);
    let src = "(let ((t (ok (dial \"localhost\"))) (r (tls-read 10 t)) (w (tls-write #x\"01\" t)) (r2 (tls-read 10 t))) (Pair r (Pair (eq (err-of r) (err-of w)) (eq (err-of r) (err-of r2)))))";
    let check = |port: u16, what: &str| {
        let d = defs(port, &ca)
            + "(def err-of (fn (r) (match r ((Ok x) \"ok\") ((Err e) (show e)))))\n";
        for seed in 0..5 {
            let v = value_with(&d, src, seed);
            assert!(
                v.starts_with("(Pair (Err (NetOther \"tls: ") && v.ends_with(" (Pair true true))"),
                "{what}, seed {seed}: {v}"
            );
        }
    };
    // Garbage on the raw stream once the handshake is done.
    let after = serve_with(&leaf, |_, s| {
        if finish_handshake(s) && s.sock.write_all(GARBAGE).is_ok() {
            let _ = how_it_ended(s);
        }
    });
    check(after.port, "after the handshake");
    // Garbage right behind the server's first flight, in the same write, so the client most
    // likely reads its Finished and the bad record at once: tls-connect still succeeds.
    let behind = serve_with(&leaf, |_, s| {
        let mut flight = Vec::new();
        while !s.conn.wants_write() {
            if s.conn.read_tls(&mut s.sock).is_err() || s.conn.process_new_packets().is_err() {
                return;
            }
        }
        while s.conn.wants_write() {
            if s.conn.write_tls(&mut flight).is_err() {
                return;
            }
        }
        flight.extend_from_slice(GARBAGE);
        if s.sock.write_all(&flight).is_ok() {
            let mut b = [0u8; 4096];
            while matches!(s.sock.read(&mut b), Ok(n) if n > 0) {}
        }
    });
    check(behind.port, "behind the first flight");
}

/// A server that finishes the handshake, reads nothing for 500 ms, then reads to the end and
/// reports how many bytes came and whether they were `a`s then a 2.
fn stalling(leaf: &Leaf) -> (u16, mpsc::Receiver<String>) {
    let (tx, rx) = report();
    let srv = serve_quiet(leaf, move |_, s| {
        if !finish_handshake(s) {
            return;
        }
        std::thread::sleep(Duration::from_millis(500));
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

/// One writer (A21), and cancellation (A22): a second tls-write is Busy while a parked one holds
/// the slot (32 MiB, as N4's tests write: macOS's loopback buffers can take a few MiB unread);
/// a cancelled one leaves the TlsConn usable, and its handed-off plaintext still goes
/// out ahead of the next write's.
#[test]
fn a_parked_write_holds_its_slot_and_a_cancelled_one_still_sends() {
    let ca = Ca::new("alang test CA");
    let leaf = good_leaf(&ca);
    let src = "(scope (fn (s) (let ((t (ok (dial \"localhost\"))) (big (dbl #x\"61\" 25)) (a (spawn (fn () (timeout 200 (fn () (tls-write big t)))) s)) (u (sleep 50)) (b (tls-write #x\"02\" t)) (ra (await a)) (c (tls-write #x\"02\" t)) (x (tls-close t))) (Pair b (Pair ra c)))))";
    for seed in 0..5 {
        let (port, rx) = stalling(&leaf);
        assert_eq!(
            value_with(&defs(port, &ca), src, seed),
            "(Pair (Err (Busy)) (Pair (None) (Ok unit)))",
            "seed {seed}"
        );
        let got = rx.recv_timeout(Duration::from_secs(5)).expect("a report");
        let parts: Vec<&str> = got.split(' ').collect();
        let n: usize = parts[1].parse().unwrap();
        assert_eq!(
            (parts[0], parts[2]),
            ("close_notify", "true"),
            "seed {seed}: {got}"
        );
        // Some of the cancelled write went out, but not all of it (it parked).
        assert!(n > 1 && n <= (1 << 25), "seed {seed}: {got}");
    }
}
