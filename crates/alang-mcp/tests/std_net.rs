//! std.net's io shells against real loopback sockets (N4 plan Task 7). They have no specs
//! (properties may not do io), so these tests pin them down: an alang client against an alang
//! `serve` in one eval, the reader against a Rust server that trickles its bytes, and
//! `connect-within`. N6 (plan Task 8): Streams over TLS against the test PKI's servers
//! (alang-tls-testkit), `tls-connect-within`, and the Stream law (a plain and a TLS Stream give
//! the same results). Ports come from port 0, so the tests run in parallel.

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::time::Duration;

use alang_interp::{Config, EvalOutcome, eval};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;
use alang_tls_testkit::{
    Ca, Leaf, Mode, Validity, finish_handshake, how_it_ended, serve, serve_raw, serve_with,
};

/// A fresh image with the embedded std installed, plus `defs` (a batch that may `use` std).
fn image(defs: &str) -> Codebase {
    let mut c = Codebase::open_in_memory().unwrap();
    c.install(&std_bundle(), None, BUILTIN).unwrap();
    if !defs.is_empty() {
        c.define(defs).unwrap_or_else(|ds| panic!("{ds:#?}"));
    }
    c
}

fn cfg(seed: u64) -> Config {
    Config {
        seed,
        timeout: Duration::from_secs(20),
        ..Config::default()
    }
}

fn value(c: &Codebase, src: &str, seed: u64) -> String {
    match eval(c, src, &cfg(seed))
        .unwrap_or_else(|ds| panic!("{src}: {ds:#?}"))
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{src}: {o:?}"),
    }
}

/// A line-echo handler for `serve`: each line it reads comes back with a `\n`, until EOF.
const ECHO: &str = "(namespace t) (use std.net)
(def echo-lines (fn (r c) (match (reader-line r)
  ((Ok (Some l)) (match (tcp-write (bytes-append l #x\"0a\") c)
    ((Ok _) (echo-lines r c))
    ((Err _) unit)))
  (_ unit))))
(def echo (fn (c) (echo-lines (reader (NetPlain c)) c)))";

#[test]
fn an_alang_client_talks_to_an_alang_server() {
    let c = image(ECHO);
    // The client sends two lines in one write (one ends in \r\n), reads both echoes, then
    // closes the listener: serve's accept sees Closed and serve returns (Ok unit) once the
    // handler has seen the client's EOF.
    let src = "(use std.net)
      (match (tcp-listen \"127.0.0.1\" 0)
        ((Err e) (Left e))
        ((Ok l) (match (listener-addr l) ((Pair h p)
          (scope (fn (s)
            (let ((srv (spawn (fn () (serve t.echo l)) s)))
              (match (tcp-connect h p)
                ((Err e) (Left e))
                ((Ok c) (let ((w (write-string \"a\\r\\nbc\\n\" (NetPlain c))) (r (reader (NetPlain c))))
                  (let ((l1 (reader-line r)) (l2 (reader-line r)))
                    (let ((u (listener-close l)) (v (tcp-close c)))
                      (Right (Pair w (Pair (Pair l1 l2) (await srv))))))))))))))))";
    for seed in 0..5 {
        assert_eq!(
            value(&c, src, seed),
            "(Right (Pair (Ok unit) (Pair (Pair (Ok (Some #x\"61\")) (Ok (Some #x\"6263\"))) (Ok unit))))",
            "seed {seed}"
        );
    }
}

#[test]
fn serve_takes_many_connections_and_closes_each() {
    let c = image(ECHO);
    // Three clients one after another; each sees its own echo. Each then shuts down its write
    // side, so its handler sees EOF and returns, and serve closes the conn: the client's next
    // reader-line is (Ok None).
    let src = "(use std.net) (use std.list)
      (match (tcp-listen \"127.0.0.1\" 0)
        ((Err e) (Left e))
        ((Ok l) (match (listener-addr l) ((Pair h p)
          (scope (fn (s)
            (let ((srv (spawn (fn () (serve t.echo l)) s)))
              (let ((rs (map (fn (i) (match (tcp-connect h p)
                          ((Err e) (Left e))
                          ((Ok c) (let ((w (write-string (string-append (show i) \"\\n\") (NetPlain c)))
                                        (r (reader (NetPlain c))))
                            (let ((x (reader-line r)) (d (tcp-shutdown c)))
                              (Right (Pair x (reader-line r))))))))
                        (Cons 1 (Cons 2 (Cons 3 (Nil)))))))
                (let ((u (listener-close l))) (Right (Pair rs (await srv))))))))))))";
    assert_eq!(
        value(&c, src, 0),
        "(Right (Pair (Cons (Right (Pair (Ok (Some #x\"31\")) (Ok (None)))) \
         (Cons (Right (Pair (Ok (Some #x\"32\")) (Ok (None)))) \
         (Cons (Right (Pair (Ok (Some #x\"33\")) (Ok (None)))) (Nil)))) (Ok unit)))"
    );
}

#[test]
fn a_handler_fault_propagates_out_of_serve() {
    let c = image("(namespace t) (def boom (fn (c) (panic \"boom\")))");
    let src = "(use std.net)
      (match (tcp-listen \"127.0.0.1\" 0)
        ((Err e) \"listen\")
        ((Ok l) (match (listener-addr l) ((Pair h p)
          (scope (fn (s)
            (let ((srv (spawn (fn () (serve t.boom l)) s)))
              (match (tcp-connect h p)
                ((Err e) \"connect\")
                ((Ok c) (let ((r (await srv))) (let ((u (tcp-close c))) \"returned\")))))))))))";
    let ds = eval(&c, src, &cfg(0)).unwrap_err();
    assert!(ds[0].message.contains("boom"), "{ds:#?}");
}

/// A server on another thread that sends `data` one byte at a time, 5 ms apart, then closes.
fn trickle(data: &'static [u8]) -> (u16, std::thread::JoinHandle<()>) {
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = l.local_addr().unwrap().port();
    let t = std::thread::spawn(move || {
        let (mut s, _) = l.accept().unwrap();
        for b in data {
            s.write_all(&[*b]).unwrap();
            s.flush().unwrap();
            std::thread::sleep(Duration::from_millis(5));
        }
    });
    (port, t)
}

#[test]
fn the_reader_reassembles_a_trickled_stream() {
    let c = image("");
    let (port, t) = trickle(b"abcdeXY\r\nZ--q\n");
    let src = format!(
        "(use std.net)
         (match (tcp-connect \"127.0.0.1\" {port})
           ((Err e) (Left e))
           ((Ok c) (let ((r (reader (NetPlain c))))
             (let ((a (reader-exact 5 r)) (z (reader-exact 0 r)) (b (reader-until #x\"0d0a\" r))
                   (d (reader-until #x\"2d2d\" r)) (e (reader-line r)) (f (reader-exact 1 r)))
               (let ((u (tcp-close c))) (Right (Pair (Pair a z) (Pair (Pair b d) (Pair e f)))))))))"
    );
    assert_eq!(
        value(&c, &src, 0),
        "(Right (Pair (Pair (Ok (Some #x\"6162636465\")) (Ok (Some #x\"\"))) \
         (Pair (Pair (Ok (Some #x\"5859\")) (Ok (Some #x\"5a\"))) (Pair (Ok (Some #x\"71\")) (Ok (None))))))"
    );
    t.join().unwrap();
}

#[test]
fn the_reader_gives_none_at_eof_and_keeps_what_it_buffered() {
    let c = image("");
    let (port, t) = trickle(b"no newline");
    // reader-line and reader-until meet EOF before their delimiter: (Ok None), and the bytes
    // stay buffered, so reader-exact still reads them; past them it is (Ok None) too. A
    // negative count and an empty delimiter are (Ok None) at once.
    let src = format!(
        "(use std.net)
         (match (tcp-connect \"127.0.0.1\" {port})
           ((Err e) (Left e))
           ((Ok c) (let ((r (reader (NetPlain c))))
             (let ((a (reader-line r)) (b (reader-until #x\"0d0a\" r)) (n (reader-exact -1 r))
                   (m (reader-until #x\"\" r)) (x (reader-exact 10 r)) (y (reader-exact 1 r)))
               (let ((u (tcp-close c))) (Right (Pair (Pair a b) (Pair (Pair n m) (Pair x y)))))))))"
    );
    assert_eq!(
        value(&c, &src, 0),
        "(Right (Pair (Pair (Ok (None)) (Ok (None))) (Pair (Pair (Ok (None)) (Ok (None))) \
         (Pair (Ok (Some #x\"6e6f206e65776c696e65\")) (Ok (None))))))"
    );
    t.join().unwrap();
}

#[test]
fn connect_within_connects_or_reports_the_error() {
    let c = image("");
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let open = l.local_addr().unwrap().port();
    // A port nothing listens on: the local port of a held, connected socket (on macOS a bound
    // port that does not listen makes connect time out instead of refusing).
    let held = TcpStream::connect(("127.0.0.1", open)).unwrap();
    let (_accepted, _) = l.accept().unwrap();
    let closed = held.local_addr().unwrap().port();
    let probe = |port: u16| {
        format!(
            "(use std.net)
             (match (connect-within 1000 \"127.0.0.1\" {port})
               ((Some (Ok c)) (let ((u (tcp-close c))) \"connected\"))
               ((Some (Err e)) (show e))
               ((None) \"timed out\"))"
        )
    };
    assert_eq!(value(&c, &probe(open), 0), "\"connected\"");
    assert_eq!(value(&c, &probe(closed), 0), "\"(Refused)\"");
    drop(held);
    drop(l);
}

/// A server on another thread that sends `data` in `chunk`-byte writes, 1 ms apart, then closes.
fn trickle_chunks(data: Vec<u8>, chunk: usize) -> (u16, std::thread::JoinHandle<()>) {
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = l.local_addr().unwrap().port();
    let t = std::thread::spawn(move || {
        let (mut s, _) = l.accept().unwrap();
        s.set_nodelay(true).unwrap();
        for c in data.chunks(chunk) {
            s.write_all(c).unwrap();
            s.flush().unwrap();
            std::thread::sleep(Duration::from_millis(1));
        }
    });
    (port, t)
}

/// A long line or delimited piece that arrives in many small reads costs time linear in its
/// length: each read resumes the delimiter search where the last one stopped. A 20 kB piece in
/// 100-byte writes fits in 2000000 steps, a fifth of eval's default budget; rescanning the
/// whole buffer after every read (the first version) took more. reader-exact gathers its
/// chunks and joins them once.
#[test]
fn long_pieces_trickled_in_small_chunks_cost_linear_time() {
    let c = image("");
    for (call, tail, want) in [
        ("(reader-line r)", &b"\r\n"[..], "20000"),
        ("(reader-until #x\"2d2d\" r)", &b"--"[..], "20000"),
        ("(reader-exact 20000 r)", &b""[..], "20000"),
    ] {
        let mut data = vec![b'a'; 20_000];
        data.extend_from_slice(tail);
        let (port, t) = trickle_chunks(data, 100);
        let src = format!(
            "(use std.net)
             (match (tcp-connect \"127.0.0.1\" {port})
               ((Err e) (show e))
               ((Ok c) (let ((r (reader (NetPlain c))))
                 (match {call}
                   ((Ok (Some b)) (let ((u (tcp-close c))) (show (bytes-length b))))
                   (x (show x))))))"
        );
        let cfg = Config {
            max_steps: 2_000_000,
            timeout: Duration::from_secs(20),
            ..Config::default()
        };
        match eval(&c, &src, &cfg)
            .unwrap_or_else(|ds| panic!("{call}: {ds:#?}"))
            .outcome
        {
            EvalOutcome::Value(v) => assert_eq!(v, format!("\"{want}\""), "{call}"),
            o => panic!("{call}: {o:?}"),
        }
        t.join().unwrap();
    }
}

#[test]
fn write_string_sends_utf_8() {
    let c = image(ECHO);
    let src = "(use std.net)
      (match (tcp-listen \"127.0.0.1\" 0)
        ((Err e) (Left e))
        ((Ok l) (match (listener-addr l) ((Pair h p)
          (scope (fn (s)
            (let ((srv (spawn (fn () (serve t.echo l)) s)))
              (match (tcp-connect h p)
                ((Err e) (Left e))
                ((Ok c) (let ((w (write-string \"\u{e9}\\n\" (NetPlain c))) (r (reader (NetPlain c))))
                  (let ((x (reader-line r)))
                    (let ((u (listener-close l)) (v (tcp-close c)))
                      (Right (Pair x (await srv)))))))))))))))";
    assert_eq!(
        value(&c, src, 0),
        "(Right (Pair (Ok (Some #x\"c3a9\")) (Ok unit)))"
    );
}

/// serve's (Err e) path: a second serve on a listener the first is accepting on gets Busy from
/// tcp-accept. The second waits 50 ms first, so the first is parked in tcp-accept (plan A24).
#[test]
fn a_second_serve_on_a_busy_listener_returns_busy() {
    let c = image(ECHO);
    let src = "(use std.net)
      (match (tcp-listen \"127.0.0.1\" 0)
        ((Err e) (Left e))
        ((Ok l) (scope (fn (s)
          (let ((a (spawn (fn () (serve t.echo l)) s)))
            (let ((u (sleep 50)))
              (let ((b (serve t.echo l)))
                (let ((v (listener-close l))) (Right (Pair b (await a)))))))))))";
    for seed in 0..5 {
        assert_eq!(
            value(&c, src, seed),
            "(Right (Pair (Err (Busy)) (Ok unit)))",
            "seed {seed}"
        );
    }
}

/// The bounded readers at their limits, against a peer that trickles one byte at a time: a
/// piece of exactly max bytes fits and max + 1 is too long, the buffer holds no more than max
/// plus the delimiter, and reader-rest gives what it holds (after NetTooLong, and the tail
/// after NetEof).
#[test]
fn bounded_readers_stop_at_their_limit() {
    let c = image("");
    let (port, t) = trickle(b"aaaa\r\nbbbbb\nxyz--wxyz--tail");
    let src = format!(
        "(use std.net)
         (match (tcp-connect \"127.0.0.1\" {port})
           ((Err e) (Left e))
           ((Ok c) (let ((r (reader (NetPlain c))))
             (let ((n (reader-line-max -1 r)) (z (reader-until-max #x\"\" 5 r))
                   (a (reader-line-max 4 r)) (b (reader-line-max 4 r)) (b2 (reader-rest r))
                   (x (reader-until-max #x\"2d2d\" 3 r)) (w (reader-until-max #x\"2d2d\" 3 r))
                   (w2 (reader-rest r)) (e (reader-line-max 10 r)) (e2 (reader-rest r)))
               (let ((u (tcp-close c)))
                 (Right (Pair (Pair n z) (Pair (Pair a (Pair b b2)) (Pair (Pair x (Pair w w2)) (Pair e e2))))))))))"
    );
    assert_eq!(
        value(&c, &src, 0),
        "(Right (Pair (Pair (Ok (NetTooLong)) (Ok (NetEof))) \
         (Pair (Pair (Ok (NetGot #x\"61616161\")) (Pair (Ok (NetTooLong)) #x\"62626262620a\")) \
         (Pair (Pair (Ok (NetGot #x\"78797a\")) (Pair (Ok (NetTooLong)) #x\"7778797a2d\")) \
         (Pair (Ok (NetEof)) #x\"2d7461696c\")))))"
    );
    t.join().unwrap();
}

/// A hostile peer streams bytes without a newline as fast as it can: reader-line-max gives
/// NetTooLong once max + 2 bytes are buffered, at once, holding no more than that.
#[test]
fn a_peer_streaming_without_newlines_is_too_long_quickly() {
    let c = image("");
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = l.local_addr().unwrap().port();
    let t = std::thread::spawn(move || {
        let (mut s, _) = l.accept().unwrap();
        let chunk = [b'a'; 4096];
        // Until the client closes: then a write fails.
        while s.write_all(&chunk).is_ok() {}
    });
    let src = format!(
        "(use std.net)
         (match (tcp-connect \"127.0.0.1\" {port})
           ((Err e) (Left e))
           ((Ok c) (let ((r (reader (NetPlain c))))
             (let ((x (reader-line-max 1000 r)))
               (let ((n (bytes-length (reader-rest r))) (u (tcp-close c)))
                 (Right (Pair x n)))))))"
    );
    let start = std::time::Instant::now();
    assert_eq!(value(&c, &src, 0), "(Right (Pair (Ok (NetTooLong)) 1002))");
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "{:?}",
        start.elapsed()
    );
    t.join().unwrap();
}

/// A max near the largest Int: the bounded readers' arithmetic is on the buffer's side, so
/// nothing wraps, and a line or piece of any length fits.
#[test]
fn bounded_readers_take_the_largest_int_as_max() {
    let c = image("");
    let (port, t) = trickle(b"ab\r\ncd--e");
    let src = format!(
        "(use std.net)
         (match (tcp-connect \"127.0.0.1\" {port})
           ((Err e) (Left e))
           ((Ok c) (let ((r (reader (NetPlain c))))
             (let ((a (reader-line-max 4611686018427387903 r))
                   (b (reader-until-max #x\"2d2d\" 4611686018427387903 r))
                   (e (reader-line-max 4611686018427387903 r)) (f (reader-rest r)))
               (let ((u (tcp-close c))) (Right (Pair (Pair a b) (Pair e f))))))))"
    );
    assert_eq!(
        value(&c, &src, 0),
        "(Right (Pair (Pair (Ok (NetGot #x\"6162\")) (Ok (NetGot #x\"6364\"))) (Pair (Ok (NetEof)) #x\"65\")))"
    );
    t.join().unwrap();
}

fn good_leaf(ca: &Ca) -> Leaf {
    ca.leaf(&["localhost", "127.0.0.1"], Validity::Good)
}

/// `(tls-connect-within 5000 CA "localhost" PORT)`'s Stream, or a panic: as a def `t.dial`.
fn dial_defs(ca: &Ca, port: u16) -> String {
    format!(
        "(namespace t) (use std.net)
         (def ca (Some (string->bytes \"{}\")))
         (def dial (fn () (match (tls-connect-within 5000 ca \"localhost\" {port})
           ((Some (Ok s)) s)
           ((Some (Err e)) (panic (show e)))
           ((None) (panic \"timed out\")))))",
        ca.pem_literal()
    )
}

/// A TLS server that sends "a\r\nbc\n" one byte per TLS record: reader-line reassembles the
/// lines across records exactly as across TCP reads.
#[test]
fn tls_stream_reader_lines() {
    let ca = Ca::new("alang test CA");
    let srv = serve_with(&good_leaf(&ca), |_, s| {
        if !finish_handshake(s) {
            return;
        }
        for b in b"a\r\nbc\n" {
            // One write and flush per byte: one record each.
            if s.write_all(&[*b]).and_then(|_| s.flush()).is_err() {
                return;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        let _ = how_it_ended(s);
    });
    let c = image(&dial_defs(&ca, srv.port));
    let src = "(use std.net)
      (let ((s (t.dial)))
        (let ((r (reader s)))
          (let ((a (reader-line r)) (b (reader-line r)))
            (let ((u (stream-close s))) (Pair a b)))))";
    for seed in 0..3 {
        assert_eq!(
            value(&c, src, seed),
            "(Pair (Ok (Some #x\"61\")) (Ok (Some #x\"6263\")))",
            "seed {seed}"
        );
    }
}

/// tls-connect-within: a Stream within the time; None when the handshake can't finish in it
/// (a server that never answers); the TLS error when verification fails; the TCP error as
/// TlsNet.
#[test]
fn tls_connect_within() {
    let ca = Ca::new("alang test CA");
    let echo = serve(&good_leaf(&ca), Mode::Echo);
    let silent = serve(&good_leaf(&ca), Mode::Silent);
    let other = Ca::new("another CA");
    // A port nothing listens on (as connect_within_connects_or_reports_the_error).
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let held = TcpStream::connect(l.local_addr().unwrap()).unwrap();
    let (_accepted, _) = l.accept().unwrap();
    let closed = held.local_addr().unwrap().port();
    let c = image("");
    let probe = |ms: u32, ca: &Ca, port: u16| {
        format!(
            "(use std.net)
             (match (tls-connect-within {ms} (Some (string->bytes \"{}\")) \"localhost\" {port})
               ((Some (Ok s)) (match s
                 ((NetTls t) (let ((i (tls-info t)) (u (stream-close s))) (show i)))
                 ((NetPlain c) \"plain\")))
               ((Some (Err e)) (show e))
               ((None) \"timed out\"))",
            ca.pem_literal()
        )
    };
    assert_eq!(
        value(&c, &probe(5000, &ca, echo.port), 0),
        "\"(Pair \\\"TLSv1.3\\\" \\\"\\\")\""
    );
    let start = std::time::Instant::now();
    assert_eq!(value(&c, &probe(200, &ca, silent.port), 0), "\"timed out\"");
    assert!(
        start.elapsed() < Duration::from_secs(5),
        "{:?}",
        start.elapsed()
    );
    assert_eq!(
        value(&c, &probe(5000, &other, echo.port), 0),
        "\"(UntrustedRoot)\""
    );
    assert_eq!(
        value(&c, &probe(5000, &ca, closed), 0),
        "\"(TlsNet (Refused))\""
    );
    drop(held);
}

/// The Stream law (spec §7): the same program over a plain Stream and a TLS Stream, each to a
/// byte-echo server, gives the same results.
#[test]
fn plain_and_tls_streams_agree() {
    let ca = Ca::new("alang test CA");
    let tls = serve(&good_leaf(&ca), Mode::Echo);
    let plain = serve_raw(|_, tcp| {
        let mut b = [0u8; 4096];
        while let Ok(n) = tcp.read(&mut b) {
            if n == 0 || tcp.write_all(&b[..n]).is_err() {
                return;
            }
        }
    });
    let defs = format!(
        "{}
         (def plain (fn () (match (tcp-connect \"127.0.0.1\" {}) ((Ok c) (NetPlain c)) ((Err e) (panic (show e))))))
         (def talk (fn (s)
           (let ((w (write-string \"a\\r\\nbc\\n\" s)) (v (stream-write #x\"78797a2d2d71\" s)) (r (reader s)))
             (let ((l1 (reader-line r)) (l2 (reader-line r)) (e (reader-exact 2 r))
                   (u (reader-until #x\"2d2d\" r)) (q (reader-exact 1 r)) (x (reader-rest r)))
               (let ((z (stream-close s)))
                 (Pair (Pair w v) (Pair (Pair l1 l2) (Pair (Pair e u) (Pair q x)))))))))",
        dial_defs(&ca, tls.port),
        plain.port
    );
    let c = image(&defs);
    let want = "(Pair (Pair (Ok unit) (Ok unit)) (Pair (Pair (Ok (Some #x\"61\")) (Ok (Some #x\"6263\"))) \
                (Pair (Pair (Ok (Some #x\"7879\")) (Ok (Some #x\"7a\"))) (Pair (Ok (Some #x\"71\")) #x\"\"))))";
    for seed in 0..3 {
        let p = value(&c, "(t.talk (t.plain))", seed);
        let t = value(&c, "(t.talk (t.dial))", seed);
        assert_eq!(p, t, "seed {seed}");
        assert_eq!(p, want, "seed {seed}");
    }
}

// ---------------------------------------------------------------- std.http over https (Task 9)

/// One HTTP request read off `s` (TLS or plain): its head without the empty line, and its body
/// by Content-Length. None at EOF or an error before a whole request.
fn read_request(s: &mut impl Read) -> Option<(String, Vec<u8>)> {
    let mut head = Vec::new();
    let mut b = [0u8; 1];
    while !head.ends_with(b"\r\n\r\n") {
        match s.read(&mut b) {
            Ok(1) => head.push(b[0]),
            _ => return None,
        }
    }
    let head = String::from_utf8(head[..head.len() - 4].to_vec()).unwrap();
    let n = head
        .lines()
        .find_map(|l| {
            let (k, v) = l.split_once(':')?;
            k.eq_ignore_ascii_case("content-length")
                .then(|| v.trim().parse::<usize>().unwrap())
        })
        .unwrap_or(0);
    let mut body = vec![0; n];
    s.read_exact(&mut body).ok()?;
    Some((head, body))
}

/// Answers every request on the connection with `answer(head)`, until EOF; each head goes to
/// `seen`.
fn answering<S: Read + Write>(
    s: &mut S,
    seen: &std::sync::Mutex<Vec<String>>,
    answer: &(impl Fn(&str) -> Vec<u8> + ?Sized),
) {
    while let Some((head, _)) = read_request(s) {
        seen.lock().unwrap().push(head.clone());
        if s.write_all(&answer(&head)).and_then(|_| s.flush()).is_err() {
            return;
        }
    }
}

type Seen = std::sync::Arc<std::sync::Mutex<Vec<String>>>;

/// An HTTP-over-TLS server with `leaf`, answering each request with `answer(head)`.
fn https_server(
    leaf: &Leaf,
    answer: impl Fn(&str) -> Vec<u8> + Send + Sync + 'static,
) -> (alang_tls_testkit::Server, Seen) {
    let seen: Seen = Default::default();
    let s2 = seen.clone();
    let srv = serve_with(leaf, move |_, s| answering(s, &s2, &answer));
    (srv, seen)
}

/// A plain HTTP server, answering each request with `answer(head)`.
fn http_server(
    answer: impl Fn(&str) -> Vec<u8> + Send + Sync + 'static,
) -> (alang_tls_testkit::Server, Seen) {
    let seen: Seen = Default::default();
    let s2 = seen.clone();
    let srv = serve_raw(move |_, s| answering(s, &s2, &answer));
    (srv, seen)
}

fn ok_text(body: &str) -> Vec<u8> {
    format!(
        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{body}",
        body.len()
    )
    .into_bytes()
}

/// `t.ca` (the test CA's PEM as extra-ca), `(t.cl)` (a client trusting it) and `(t.brief r)`:
/// a request's result as (Ok (Pair status body-text)) or (Err e).
fn https_defs(ca: &Ca) -> String {
    format!(
        "(namespace t) (use std.http)
         (def ca (Some (string->bytes \"{}\")))
         (def cl (fn () (client-with ca 5 1000000 4)))
         (def brief (fn (r) (match r
           ((Ok (HttpResponse code _ _ body)) (match (bytes->string body)
             ((Some s) (Ok (Pair code s)))
             ((None) (Ok (Pair code \"?\")))))
           ((Err e) (Err e)))))",
        ca.pem_literal()
    )
}

fn conns(s: &alang_tls_testkit::Server) -> usize {
    s.conns.load(std::sync::atomic::Ordering::SeqCst)
}

/// A chunked response with trailers, over https: dechunked as over http.
#[test]
fn https_get_dechunks_a_body_with_trailers() {
    let ca = Ca::new("alang test CA");
    let (srv, seen) = https_server(&good_leaf(&ca), |_| {
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n2;x=y\r\nde\r\n0\r\nT: 1\r\n\r\n"
            .to_vec()
    });
    let c = image(&https_defs(&ca));
    let src = format!(
        "(use std.http) (t.brief (get \"https://localhost:{}/a?b\" (t.cl)))",
        srv.port
    );
    assert_eq!(value(&c, &src, 0), "(Ok (Pair 200 \"abcde\"))");
    let heads = seen.lock().unwrap().clone();
    assert!(heads[0].starts_with("GET /a?b HTTP/1.1\r\n"), "{heads:?}");
    // Not the default port, so the Host header carries it.
    assert!(
        heads[0].contains(&format!("\r\nHost: localhost:{}\r\n", srv.port)),
        "{heads:?}"
    );
}

/// Keep-alive over https: two gets share one TLS connection; with Connection: close, two.
#[test]
fn https_keep_alive_reuses_a_tls_connection() {
    let ca = Ca::new("alang test CA");
    let c = image(&https_defs(&ca));
    for (answer, want) in [
        (&b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"[..], 1),
        (
            &b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 2\r\n\r\nok"[..],
            2,
        ),
    ] {
        let (srv, _) = https_server(&good_leaf(&ca), move |_| answer.to_vec());
        let src = format!(
            "(use std.http)
             (let ((cl (t.cl)) (u \"https://localhost:{}/\"))
               (let ((a (t.brief (get u cl)))) (Pair a (t.brief (get u cl)))))",
            srv.port
        );
        assert_eq!(
            value(&c, &src, 0),
            "(Pair (Ok (Pair 200 \"ok\")) (Ok (Pair 200 \"ok\")))"
        );
        assert_eq!(conns(&srv), want);
    }
}

/// The pool is keyed by origin: an http and an https server on 127.0.0.1 (two ports, one
/// plain and one TLS) each keep their own connection across interleaved requests. The ports
/// differ, so this checks the host:port part of the key end to end; the scheme part (an http
/// and an https url on the same host and port get different keys) is pinned by
/// internal.origin's spec examples.
#[test]
fn the_pool_is_keyed_by_scheme_host_and_port() {
    let ca = Ca::new("alang test CA");
    let (tls, _) = https_server(&good_leaf(&ca), |_| ok_text("s"));
    let (plain, _) = http_server(|_| ok_text("p"));
    let c = image(&https_defs(&ca));
    let src = format!(
        "(use std.http) (use std.list)
         (let ((cl (t.cl)))
           (map (fn (u) (t.brief (get u cl)))
             (Cons \"http://127.0.0.1:{p}/\" (Cons \"https://127.0.0.1:{s}/\"
             (Cons \"http://127.0.0.1:{p}/x\" (Cons \"https://127.0.0.1:{s}/y\" (Nil)))))))",
        p = plain.port,
        s = tls.port
    );
    assert_eq!(
        value(&c, &src, 0),
        "(Cons (Ok (Pair 200 \"p\")) (Cons (Ok (Pair 200 \"s\")) \
         (Cons (Ok (Pair 200 \"p\")) (Cons (Ok (Pair 200 \"s\")) (Nil)))))"
    );
    assert_eq!((conns(&plain), conns(&tls)), (1, 1));
}

/// An https response redirecting to http is refused: the http server is never contacted.
#[test]
fn an_https_to_http_redirect_is_insecure() {
    let ca = Ca::new("alang test CA");
    let (plain, _) = http_server(|_| ok_text("p"));
    let loc = format!("http://127.0.0.1:{}/", plain.port);
    let (tls, _) = https_server(&good_leaf(&ca), move |_| {
        format!("HTTP/1.1 302 Found\r\nLocation: {loc}\r\nContent-Length: 0\r\n\r\n").into_bytes()
    });
    let c = image(&https_defs(&ca));
    let src = format!(
        "(use std.http) (t.brief (get \"https://localhost:{}/\" (t.cl)))",
        tls.port
    );
    assert_eq!(value(&c, &src, 0), "(Err (InsecureRedirect))");
    assert_eq!((conns(&tls), conns(&plain)), (1, 0));
}

/// http to https is followed; the scheme change makes it another origin, so credentials are
/// dropped even on the same host.
#[test]
fn an_http_to_https_redirect_is_followed_without_credentials() {
    let ca = Ca::new("alang test CA");
    let (tls, seen) = https_server(&good_leaf(&ca), |_| ok_text("secure"));
    let loc = format!("https://localhost:{}/x", tls.port);
    let (plain, plain_seen) = http_server(move |_| {
        format!("HTTP/1.1 307 Temporary Redirect\r\nLocation: {loc}\r\nContent-Length: 0\r\n\r\n")
            .into_bytes()
    });
    let c = image(&https_defs(&ca));
    let src = format!(
        "(use std.http)
         (t.brief (request (HttpRequest \"GET\" (HttpUrl \"localhost\" {} \"/\" \"\")
                             (Cons (Pair \"Authorization\" \"Basic x\") (Cons (Pair \"X\" \"1\") (Nil))) #x\"\")
                           (t.cl)))",
        plain.port
    );
    assert_eq!(value(&c, &src, 0), "(Ok (Pair 200 \"secure\"))");
    let first = plain_seen.lock().unwrap()[0].clone();
    assert!(first.contains("\r\nAuthorization: Basic x"), "{first}");
    let heads = seen.lock().unwrap().clone();
    assert!(heads[0].starts_with("GET /x HTTP/1.1\r\n"), "{heads:?}");
    assert!(heads[0].contains("\r\nX: 1"), "{heads:?}");
    assert!(!heads[0].contains("Authorization"), "{heads:?}");
}

/// Verification failures are (Tls e): no extra-ca (client-new trusts the OS store only), a
/// certificate for another name, and an https URL served by a plain HTTP server. A TCP failure
/// is (Net e), as for http.
#[test]
fn https_verification_failures_are_tls_errors() {
    let ca = Ca::new("alang test CA");
    let (good, _) = https_server(&good_leaf(&ca), |_| ok_text("s"));
    let (named, _) = https_server(&ca.leaf(&["localhost"], Validity::Good), |_| ok_text("s"));
    let plain = alang_tls_testkit::plain();
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let closed = l.local_addr().unwrap().port();
    drop(l);
    let c = image(&https_defs(&ca));
    let get = |url: String, client: &str| {
        value(
            &c,
            &format!("(use std.http) (t.brief (get \"{url}\" {client}))"),
            0,
        )
    };
    assert_eq!(
        get(
            format!("https://localhost:{}/", good.port),
            "(client-new unit)"
        ),
        "(Err (Tls (UntrustedRoot)))"
    );
    let v = get(format!("https://127.0.0.1:{}/", named.port), "(t.cl)");
    assert!(v.starts_with("(Err (Tls (NameMismatch \""), "{v}");
    let v = get(format!("https://localhost:{}/", plain.port), "(t.cl)");
    assert!(v.starts_with("(Err (Tls (Handshake \""), "{v}");
    assert_eq!(
        get(format!("https://127.0.0.1:{closed}/"), "(t.cl)"),
        "(Err (Net (Refused)))"
    );
}

/// The stale-connection retry applies to https: the server closes the pooled TLS connection
/// after the first response, with close_notify (the next read is EOF) or without it (a bare
/// FIN, which reads as (Err (Reset))); either way the second get is sent again on a new one.
fn stale_tls_retry(close_notify: bool) {
    let ca = Ca::new("alang test CA");
    let srv = serve_with(&good_leaf(&ca), move |i, s| {
        if read_request(s).is_none() {
            return;
        }
        let body = if i == 0 { "one" } else { "two" };
        if s.write_all(&ok_text(body)).and_then(|_| s.flush()).is_err() {
            return;
        }
        if i == 0 {
            if close_notify {
                s.conn.send_close_notify();
                let _ = s.flush();
            }
            let _ = s.sock.shutdown(std::net::Shutdown::Write);
            let _ = how_it_ended(s);
        } else {
            while read_request(s).is_some() {}
        }
    });
    let c = image(&https_defs(&ca));
    let src = format!(
        "(use std.http)
         (let ((cl (t.cl)) (u \"https://localhost:{}/\"))
           (let ((a (t.brief (get u cl))) (w (sleep 200))) (Pair a (t.brief (get u cl)))))",
        srv.port
    );
    assert_eq!(
        value(&c, &src, 0),
        "(Pair (Ok (Pair 200 \"one\")) (Ok (Pair 200 \"two\")))",
        "close_notify {close_notify}"
    );
    assert_eq!(conns(&srv), 2, "close_notify {close_notify}");
}

#[test]
fn a_stale_pooled_tls_connection_is_retried_for_get() {
    stale_tls_retry(true);
}

#[test]
fn a_stale_pooled_tls_connection_closed_without_close_notify_is_retried() {
    stale_tls_retry(false);
}
