//! std.net's io shells against real loopback sockets (N4 plan Task 7). They have no specs
//! (properties may not do io), so these tests pin them down: an alang client against an alang
//! `serve` in one eval, the reader against a Rust server that trickles its bytes, and
//! `connect-within`. Ports come from port 0, so the tests run in parallel.

use std::io::Write;
use std::net::{TcpListener, TcpStream};
use std::time::Duration;

use alang_interp::{Config, EvalOutcome, eval};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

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
  ((Ok (Some l)) (match (tcp-write c (bytes-append l #x\"0a\"))
    ((Ok _) (echo-lines r c))
    ((Err _) unit)))
  (_ unit))))
(def echo (fn (c) (echo-lines (reader c) c)))";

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
            (let ((srv (spawn s (fn () (serve l t.echo)))))
              (match (tcp-connect h p)
                ((Err e) (Left e))
                ((Ok c) (let ((w (write-string c \"a\\r\\nbc\\n\")) (r (reader c)))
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
            (let ((srv (spawn s (fn () (serve l t.echo)))))
              (let ((rs (map (fn (i) (match (tcp-connect h p)
                          ((Err e) (Left e))
                          ((Ok c) (let ((w (write-string c (string-append (show i) \"\\n\")))
                                        (r (reader c)))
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
            (let ((srv (spawn s (fn () (serve l t.boom)))))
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
           ((Ok c) (let ((r (reader c)))
             (let ((a (reader-exact r 5)) (z (reader-exact r 0)) (b (reader-until r #x\"0d0a\"))
                   (d (reader-until r #x\"2d2d\")) (e (reader-line r)) (f (reader-exact r 1)))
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
           ((Ok c) (let ((r (reader c)))
             (let ((a (reader-line r)) (b (reader-until r #x\"0d0a\")) (n (reader-exact r -1))
                   (m (reader-until r #x\"\")) (x (reader-exact r 10)) (y (reader-exact r 1)))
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
