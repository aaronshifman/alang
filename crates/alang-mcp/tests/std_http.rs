//! std.http's client against Rust test servers on loopback (N4 plan Task 9). The client is an
//! io shell, so these tests pin it down: framing over real reads, keep-alive pooling, the one
//! retry on a stale pooled connection, redirects, max-body, malformed responses, and the
//! requests it refuses before sending anything (A26). Each server binds 127.0.0.1:0, counts
//! its connections and runs a script per connection on a thread of its own.

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;

use alang_interp::{Config, EvalOutcome, eval};
use alang_mcp::stdlib::{BUILTIN, std_bundle};
use alang_store::Codebase;

/// How long a wait that ends as soon as what it waits for arrives (a request, an eval, the
/// server seeing EOF) may take before the test fails: long, as the machine may be loaded
/// (parallel test runs).
const WAIT: Duration = Duration::from_secs(120);

/// A fresh image with std installed: a snapshot of one installed once for the whole binary
/// (installing std takes seconds, many under load, and every test needs one).
fn image() -> Codebase {
    static BASE: OnceLock<Mutex<Codebase>> = OnceLock::new();
    let base = BASE.get_or_init(|| {
        let mut c = Codebase::open_in_memory().unwrap();
        c.install(&std_bundle(), None, BUILTIN).unwrap();
        Mutex::new(c)
    });
    // A test that panicked while snapshotting leaves the base as it was: snapshot only reads.
    let base = base.lock().unwrap_or_else(|e| e.into_inner());
    base.snapshot().unwrap()
}

fn value(c: &Codebase, src: &str) -> String {
    let cfg = Config {
        timeout: WAIT,
        ..Config::default()
    };
    match eval(c, src, &cfg)
        .unwrap_or_else(|ds| panic!("{src}: {ds:#?}"))
        .outcome
    {
        EvalOutcome::Value(v) => v,
        o => panic!("{src}: {o:?}"),
    }
}

/// A test server: its port, and how many connections it has accepted.
struct Srv {
    port: u16,
    conns: Arc<AtomicUsize>,
}

impl Srv {
    fn conns(&self) -> usize {
        self.conns.load(Ordering::SeqCst)
    }
    fn url(&self, path: &str) -> String {
        format!("http://127.0.0.1:{}{path}", self.port)
    }
}

/// Binds 127.0.0.1:0 and accepts forever on a thread, running `script(i, stream)` for the
/// i-th connection (from 0) on a thread of its own, so a connection the client keeps idle
/// does not hold up the next.
fn server(script: impl Fn(usize, &mut TcpStream) + Send + Sync + 'static) -> Srv {
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = l.local_addr().unwrap().port();
    let conns = Arc::new(AtomicUsize::new(0));
    let (n, script) = (Arc::clone(&conns), Arc::new(script));
    std::thread::spawn(move || {
        for s in l.incoming() {
            let Ok(mut s) = s else { return };
            let i = n.fetch_add(1, Ordering::SeqCst);
            let script = Arc::clone(&script);
            std::thread::spawn(move || {
                s.set_read_timeout(Some(WAIT)).unwrap();
                script(i, &mut s)
            });
        }
    });
    Srv { port, conns }
}

/// One request read off `s`: its head (request line and headers, without the empty line) and
/// its body (by Content-Length). None at EOF before a request.
fn read_request(s: &mut TcpStream) -> Option<(String, Vec<u8>)> {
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

fn respond(s: &mut TcpStream, text: &[u8]) {
    s.write_all(text).unwrap();
    s.flush().unwrap();
}

/// Serves every request on the connection with `answer(head, body)`, until EOF.
fn each_request(
    answer: impl Fn(&str, &[u8]) -> Vec<u8> + Send + Sync + 'static,
) -> impl Fn(usize, &mut TcpStream) + Send + Sync + 'static {
    move |_, s| {
        while let Some((head, body)) = read_request(s) {
            if s.write_all(&answer(&head, &body)).is_err() {
                return;
            }
        }
    }
}

fn ok(body: &str) -> Vec<u8> {
    format!(
        "HTTP/1.1 200 OK\r\nContent-Length: {}\r\n\r\n{body}",
        body.len()
    )
    .into_bytes()
}

/// An expression giving (Right (Pair status body)) or (Left error) for a call `call` on a client
/// `cl` bound by `client`.
fn status_body(client: &str, call: &str) -> String {
    format!(
        "(use std.http)
         (let ((cl {client}))
           (match {call}
             ((Ok (HttpResponse s _ _ b)) (Right (Pair s b)))
             ((Err e) (Left e))))"
    )
}

#[test]
fn a_chunked_body_with_trailers_is_dechunked() {
    let c = image();
    let srv = server(each_request(|_, _| {
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\nX-T: 1\r\n\r\n"
            .to_vec()
    }));
    let src = status_body(
        "(client-new unit)",
        &format!("(get \"{}\" cl)", srv.url("/")),
    );
    assert_eq!(value(&c, &src), "(Right (Pair 200 #x\"68656c6c6f\"))");
}

#[test]
fn a_close_delimited_body_is_everything_until_eof() {
    let c = image();
    let srv = server(|_, s| {
        read_request(s).unwrap();
        respond(s, b"HTTP/1.1 200 OK\r\n\r\nab");
        std::thread::sleep(Duration::from_millis(20));
        respond(s, b"cd");
    });
    let src = status_body(
        "(client-new unit)",
        &format!("(get \"{}\" cl)", srv.url("/")),
    );
    assert_eq!(value(&c, &src), "(Right (Pair 200 #x\"61626364\"))");
    // The connection ended on EOF, so it is not pooled: a second get opens another.
    let two = format!(
        "(use std.http)
         (let ((cl (client-new unit)))
           (let ((a (get \"{u}\" cl)) (b (get \"{u}\" cl)))
             (match (Pair a b) ((Pair (Ok _) (Ok (HttpResponse s _ _ x))) (Right x)) (_ (Left unit)))))",
        u = srv.url("/")
    );
    assert_eq!(value(&c, &two), "(Right #x\"61626364\")");
    assert_eq!(srv.conns(), 3);
}

#[test]
fn a_large_body_arrives_over_many_reads() {
    let c = image();
    let body = "x".repeat(50_000);
    let srv = server(each_request(move |_, _| ok(&body)));
    let src = format!(
        "(use std.http)
         (match (get \"{}\" (client-new unit))
           ((Ok (HttpResponse s _ _ b)) (Right (Pair s (bytes-length b))))
           ((Err e) (Left e)))",
        srv.url("/big")
    );
    assert_eq!(value(&c, &src), "(Right (Pair 200 50000))");
}

/// What a redirect server saw: each request's head and body.
type Seen = Arc<Mutex<Vec<(String, Vec<u8>)>>>;

/// A server that answers `/start` with `code` and `Location: location`, and anything else with
/// 200 and the request's method and body, recording every request.
fn redirector(code: u16, location: String) -> (Srv, Seen) {
    let seen: Seen = Arc::default();
    let log = Arc::clone(&seen);
    let srv = server(each_request(move |head, body| {
        log.lock().unwrap().push((head.to_string(), body.to_vec()));
        if head.split(' ').nth(1) == Some("/start") {
            format!("HTTP/1.1 {code} Moved\r\nLocation: {location}\r\nContent-Length: 0\r\n\r\n")
                .into_bytes()
        } else {
            let method = head.split(' ').next().unwrap();
            ok(&format!("{method} {}", String::from_utf8_lossy(body)))
        }
    }));
    (srv, seen)
}

fn has_header(head: &str, name: &str) -> bool {
    head.lines().skip(1).any(|l| {
        l.split_once(':')
            .is_some_and(|(k, _)| k.eq_ignore_ascii_case(name))
    })
}

#[test]
fn each_redirect_kind_follows_its_rule() {
    let c = image();
    // Fetch's rules (plan A28): 303 makes everything but HEAD a GET, 301 and 302 only a POST.
    for (method, code, want, body) in [
        ("POST", 301, "GET", ""),
        ("POST", 302, "GET", ""),
        ("POST", 303, "GET", ""),
        ("POST", 307, "POST", "hi"),
        ("POST", 308, "POST", "hi"),
        ("PUT", 301, "PUT", "hi"),
        ("PUT", 302, "PUT", "hi"),
        ("PUT", 303, "GET", ""),
        ("PUT", 307, "PUT", "hi"),
    ] {
        let (srv, seen) = redirector(code, "/next".into());
        let src = status_body(
            "(client-new unit)",
            &format!(
                "(match (url-parse \"{}\") ((Ok u) (request (HttpRequest \"{method}\" u (Cons (Pair \"Content-Type\" \"text/plain\") (Nil)) #x\"6869\") cl)) ((Err e) (Err e)))",
                srv.url("/start")
            ),
        );
        let code = format!("{method} {code}");
        let text = format!("{want} {body}");
        let hex: String = text.bytes().map(|b| format!("{b:02x}")).collect();
        assert_eq!(
            value(&c, &src),
            format!("(Right (Pair 200 #x\"{hex}\"))"),
            "{code}"
        );
        let seen = seen.lock().unwrap();
        assert_eq!(seen.len(), 2, "{code}: {seen:?}");
        let (head, got) = &seen[1];
        assert!(
            head.starts_with(&format!("{want} /next HTTP/1.1\r\n")),
            "{code}: {head}"
        );
        if want == "GET" {
            assert!(!has_header(head, "content-length"), "{code}: {head}");
            assert!(!has_header(head, "content-type"), "{code}: {head}");
            assert!(got.is_empty(), "{code}");
        } else {
            assert!(has_header(head, "content-type"), "{code}: {head}");
            assert_eq!(got, b"hi", "{code}");
        }
        // The redirect and the request it led to went over one kept-alive connection.
        assert_eq!(srv.conns(), 1, "{code}");
    }
}

#[test]
fn a_redirect_may_change_host() {
    let c = image();
    let heads: Arc<Mutex<Vec<String>>> = Arc::default();
    let log = Arc::clone(&heads);
    let other = server(each_request(move |head, _| {
        log.lock().unwrap().push(head.to_string());
        ok("over there")
    }));
    let (srv, _) = redirector(302, other.url("/there"));
    let src = format!(
        "(use std.http)
         (match (get \"{}\" (client-new unit))
           ((Ok (HttpResponse s _ _ b)) (Right (Pair s (bytes->string b))))
           ((Err e) (Left e)))",
        srv.url("/start")
    );
    assert_eq!(value(&c, &src), "(Right (Pair 200 (Some \"over there\")))");
    assert_eq!((srv.conns(), other.conns()), (1, 1));
    let heads = heads.lock().unwrap();
    assert_eq!(heads.len(), 1);
    assert!(
        heads[0].contains(&format!("\r\nHost: 127.0.0.1:{}\r\n", other.port))
            || heads[0].ends_with(&format!("\r\nHost: 127.0.0.1:{}", other.port)),
        "{}",
        heads[0]
    );
}

#[test]
fn an_ftp_location_is_unsupported() {
    let c = image();
    let (srv, seen) = redirector(301, "ftp://127.0.0.1/".into());
    let src = status_body(
        "(client-new unit)",
        &format!("(get \"{}\" cl)", srv.url("/start")),
    );
    assert_eq!(value(&c, &src), "(Left (UnsupportedScheme))");
    assert_eq!(seen.lock().unwrap().len(), 1);
}

#[test]
fn a_redirect_loop_ends_after_max_redirects() {
    let c = image();
    let requests = Arc::new(AtomicUsize::new(0));
    let n = Arc::clone(&requests);
    let srv = server(each_request(move |head, _| {
        n.fetch_add(1, Ordering::SeqCst);
        let to = if head.starts_with("GET /a ") {
            "/b"
        } else {
            "/a"
        };
        format!("HTTP/1.1 302 Found\r\nLocation: {to}\r\nContent-Length: 0\r\n\r\n").into_bytes()
    }));
    let src = status_body(
        "(client-new unit)",
        &format!("(get \"{}\" cl)", srv.url("/a")),
    );
    assert_eq!(value(&c, &src), "(Left (TooManyRedirects))");
    // The request and 5 redirects: 6 requests, on one connection.
    assert_eq!(requests.load(Ordering::SeqCst), 6);
    assert_eq!(srv.conns(), 1);
    // With max-redirects 0, the first redirect response is the error.
    let none = status_body(
        "(client-with (None) 0 100 4)",
        &format!("(get \"{}\" cl)", srv.url("/a")),
    );
    assert_eq!(value(&c, &none), "(Left (TooManyRedirects))");
    assert_eq!(requests.load(Ordering::SeqCst), 7);
}

#[test]
fn a_redirect_without_a_location_is_the_response() {
    let c = image();
    let srv = server(each_request(|_, _| {
        b"HTTP/1.1 302 Found\r\nContent-Length: 2\r\n\r\nno".to_vec()
    }));
    let src = status_body(
        "(client-new unit)",
        &format!("(get \"{}\" cl)", srv.url("/")),
    );
    assert_eq!(value(&c, &src), "(Right (Pair 302 #x\"6e6f\"))");
}

/// Two gets on one client, and how many connections the server saw.
fn two_gets(answer: &'static [u8], client: &str) -> usize {
    let c = image();
    let srv = server(each_request(move |_, _| answer.to_vec()));
    let src = format!(
        "(use std.http)
         (let ((cl {client}))
           (let ((a (get \"{u}\" cl)) (b (get \"{u}\" cl)))
             (match (Pair a b)
               ((Pair (Ok (HttpResponse s _ _ x)) (Ok (HttpResponse t _ _ y))) (Right (Pair (Pair s x) (Pair t y))))
               (_ (Left unit)))))",
        u = srv.url("/")
    );
    assert_eq!(
        value(&c, &src),
        "(Right (Pair (Pair 200 #x\"6f6b\") (Pair 200 #x\"6f6b\")))",
        "{}",
        String::from_utf8_lossy(answer)
    );
    srv.conns()
}

#[test]
fn keep_alive_reuses_a_connection() {
    assert_eq!(
        two_gets(
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok",
            "(client-new unit)"
        ),
        1
    );
    assert_eq!(
        two_gets(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n",
            "(client-new unit)"
        ),
        1
    );
}

#[test]
fn connection_close_is_not_reused() {
    assert_eq!(
        two_gets(
            b"HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 2\r\n\r\nok",
            "(client-new unit)"
        ),
        2
    );
}

#[test]
fn transfer_encoding_with_content_length_is_not_reused() {
    assert_eq!(
        two_gets(
            b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\nContent-Length: 2\r\n\r\n2\r\nok\r\n0\r\n\r\n",
            "(client-new unit)"
        ),
        2
    );
}

#[test]
fn a_pool_of_zero_keeps_nothing() {
    assert_eq!(
        two_gets(
            b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok",
            "(client-with (None) 5 100 0)"
        ),
        2
    );
}

/// A server that answers the first connection's first request with keep-alive and then closes
/// it without reading on; later connections are served normally.
fn stale_after_one() -> Srv {
    server(|i, s| {
        if i == 0 {
            read_request(s).unwrap();
            respond(s, &ok("one"));
            return;
        }
        while let Some((head, _)) = read_request(s) {
            let method = head.split(' ').next().unwrap().to_string();
            if s.write_all(&ok(&method)).is_err() {
                return;
            }
        }
    })
}

#[test]
fn a_stale_pooled_connection_is_retried_for_get() {
    let c = image();
    let srv = stale_after_one();
    let src = format!(
        "(use std.http)
         (let ((cl (client-new unit)))
           (let ((a (get \"{u}\" cl)))
             ; The sleep is cosmetic: it lets the server close first, but a request that
             ; arrives before the close is reset, which is the same stale failure.
             (let ((w (sleep 50)))
               (match (get \"{u}\" cl)
                 ((Ok (HttpResponse s _ _ b)) (Right (Pair s (bytes->string b))))
                 ((Err e) (Left e))))))",
        u = srv.url("/")
    );
    assert_eq!(value(&c, &src), "(Right (Pair 200 (Some \"GET\")))");
    assert_eq!(srv.conns(), 2);
}

#[test]
fn a_stale_pooled_connection_is_not_retried_for_post() {
    let c = image();
    let srv = stale_after_one();
    let src = format!(
        "(use std.http)
         (let ((cl (client-new unit)))
           (let ((a (post \"{u}\" \"text/plain\" #x\"31\" cl)))
             ; Cosmetic, as in the GET test.
             (let ((w (sleep 50)))
               (match (post \"{u}\" \"text/plain\" #x\"32\" cl)
                 ((Ok (HttpResponse s _ _ b)) (Right (Pair s (bytes->string b))))
                 ((Err (Net _)) (Left \"net\"))
                 ((Err e) (Left (show e)))))))",
        u = srv.url("/")
    );
    assert_eq!(value(&c, &src), "(Left \"net\")");
    assert_eq!(srv.conns(), 1);
}

#[test]
fn a_body_over_max_body_is_too_large() {
    let c = image();
    let srv = server(each_request(|_, _| ok("01234567890123456789")));
    let src = status_body(
        "(client-with (None) 5 10 4)",
        &format!("(get \"{}\" cl)", srv.url("/")),
    );
    assert_eq!(value(&c, &src), "(Left (TooLarge))");
    let fits = status_body(
        "(client-with (None) 5 20 4)",
        &format!("(get \"{}\" cl)", srv.url("/")),
    );
    assert!(value(&c, &fits).starts_with("(Right (Pair 200 "));
}

#[test]
fn malformed_responses_are_bad_responses() {
    let c = image();
    for (text, why) in [
        (&b"HTTP/1.1 abc\r\n\r\n"[..], "bad status line"),
        (&b"HTTP/1.1 200 OK\r\nNo colon\r\n\r\n"[..], "bad header"),
        (
            &b"HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nab"[..],
            "connection closed early",
        ),
    ] {
        let srv = server(move |_, s| {
            read_request(s).unwrap();
            respond(s, text);
        });
        let src = status_body(
            "(client-new unit)",
            &format!("(get \"{}\" cl)", srv.url("/")),
        );
        assert_eq!(value(&c, &src), format!("(Left (BadResponse \"{why}\"))"));
    }
}

#[test]
fn a_peer_that_hangs_up_without_answering_is_a_net_error() {
    let c = image();
    let srv = server(|_, s| {
        read_request(s).unwrap();
    });
    let src = status_body(
        "(client-new unit)",
        &format!("(get \"{}\" cl)", srv.url("/")),
    );
    assert_eq!(value(&c, &src), "(Left (Net (Reset)))");
}

#[test]
fn a_refused_connection_is_a_net_error() {
    let c = image();
    // The local port of a held, connected socket: nothing listens there.
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let held = TcpStream::connect(l.local_addr().unwrap()).unwrap();
    let (_accepted, _) = l.accept().unwrap();
    let port = held.local_addr().unwrap().port();
    let src = status_body(
        "(client-new unit)",
        &format!("(get \"http://127.0.0.1:{port}/\" cl)"),
    );
    assert_eq!(value(&c, &src), "(Left (Net (Refused)))");
}

/// A26: a request with a CR, LF or other non-token byte where print-request would write it is
/// refused with BadRequest before any connection is made: the method, a header name, a header
/// value, and the url's host, path and query.
#[test]
fn injected_requests_are_refused_before_sending() {
    let c = image();
    let srv = server(each_request(|_, _| ok("sent")));
    let p = srv.port;
    for (req, why) in [
        (
            format!(
                "(HttpRequest \"GET / HTTP/1.1\\r\\nX: y\\r\\n\\r\\nGET\" (HttpUrl \"127.0.0.1\" {p} \"/\" \"\") (Nil) #x\"\")"
            ),
            "the method is not a token",
        ),
        (
            format!(
                "(HttpRequest \"GET\" (HttpUrl \"127.0.0.1\" {p} \"/\" \"\") (Cons (Pair \"X\\r\\nEvil\" \"1\") (Nil)) #x\"\")"
            ),
            "a header name is not a token",
        ),
        (
            format!(
                "(HttpRequest \"GET\" (HttpUrl \"127.0.0.1\" {p} \"/\" \"\") (Cons (Pair \"X\" \"1\\r\\nEvil: 1\") (Nil)) #x\"\")"
            ),
            "the value of header X holds a control character",
        ),
        (
            format!(
                "(HttpRequest \"GET\" (HttpUrl \"127.0.0.1\\r\\nX: 1\" {p} \"/\" \"\") (Nil) #x\"\")"
            ),
            "the url's host or port is not valid",
        ),
        (
            format!(
                "(HttpRequest \"GET\" (HttpUrl \"127.0.0.1\" {p} \"/a HTTP/1.1\\r\\nX: 1\" \"\") (Nil) #x\"\")"
            ),
            "the url's path or query holds a control byte, space or DEL",
        ),
        (
            format!(
                "(HttpRequest \"GET\" (HttpUrl \"127.0.0.1\" {p} \"/\" \"q\\r\\nX: 1\") (Nil) #x\"\")"
            ),
            "the url's path or query holds a control byte, space or DEL",
        ),
    ] {
        let src = status_body("(client-new unit)", &format!("(request {req} cl)"));
        assert_eq!(
            value(&c, &src),
            format!("(Left (BadRequest \"{why}\"))"),
            "{req}"
        );
    }
    // post's content-type is a header value.
    let src = status_body(
        "(client-new unit)",
        &format!("(post \"{}\" \"a\\r\\nX: 1\" #x\"\" cl)", srv.url("/")),
    );
    assert_eq!(
        value(&c, &src),
        "(Left (BadRequest \"the value of header Content-Type holds a control character\"))"
    );
    assert_eq!(srv.conns(), 0);
    // A clean request on the same server goes through.
    let good = status_body(
        "(client-new unit)",
        &format!("(get \"{}\" cl)", srv.url("/")),
    );
    assert_eq!(value(&c, &good), "(Right (Pair 200 #x\"73656e74\"))");
    assert_eq!(srv.conns(), 1);
}

#[test]
fn a_bad_url_is_refused_before_sending() {
    let c = image();
    for (url, err) in [
        ("ftp://127.0.0.1/", "(UnsupportedScheme)"),
        ("mailto:a@127.0.0.1", "(BadUrl)"),
        ("https:/127.0.0.1/", "(BadUrl)"),
        ("127.0.0.1/", "(BadUrl)"),
        ("http://127.0.0.1/a b", "(BadUrl)"),
    ] {
        let src = status_body("(client-new unit)", &format!("(get \"{url}\" cl)"));
        assert_eq!(value(&c, &src), format!("(Left {err})"), "{url}");
    }
}

/// Tasks sharing one client each get a connection of their own (the pool is a Mutex; nothing
/// is held across the io), and every connection ends up pooled. The three gets usually overlap
/// (the server takes 20 ms each) and open 3 connections, but a task the scheduler starts after
/// another's response would reuse its connection, so the count is at most 3 and equals the
/// pool's size.
#[test]
fn tasks_can_share_a_client() {
    let c = image();
    let srv = server(each_request(|_, _| {
        std::thread::sleep(Duration::from_millis(20));
        ok("ok")
    }));
    let src = format!(
        "(use std.http) (use std.list) (use std.task)
         (let ((cl (client-new unit)))
           (let ((rs (par-map 3 (fn (i) (match (get \"{u}\" cl) ((Ok (HttpResponse s _ _ _)) s) ((Err _) 0)))
                              (Cons 1 (Cons 2 (Cons 3 (Nil)))))))
             (match cl ((HttpClient _ _ _ _ m) (Pair rs (with-mutex (fn (xs) (Pair xs (length xs))) m))))))",
        u = srv.url("/")
    );
    let v = value(&c, &src);
    let n = srv.conns();
    assert!((1..=3).contains(&n), "{n}");
    assert_eq!(
        v,
        format!("(Pair (Cons 200 (Cons 200 (Cons 200 (Nil)))) {n})")
    );
}

#[test]
fn an_http_1_0_response_is_reused_only_with_keep_alive() {
    // The server keeps the socket open either way; without Connection: keep-alive an HTTP/1.0
    // response means close, so the client opens a second connection.
    assert_eq!(
        two_gets(
            b"HTTP/1.0 200 OK\r\nContent-Length: 2\r\n\r\nok",
            "(client-new unit)"
        ),
        2
    );
    assert_eq!(
        two_gets(
            b"HTTP/1.0 200 OK\r\nConnection: keep-alive\r\nContent-Length: 2\r\n\r\nok",
            "(client-new unit)"
        ),
        1
    );
}

/// An HTTP/1.0 server that closes after each response: its connections are not pooled, so a
/// POST (never retried) after one still succeeds, on a new connection.
#[test]
fn a_post_after_an_http_1_0_response_succeeds() {
    let c = image();
    let srv = server(|_, s| {
        if read_request(s).is_some() {
            respond(s, b"HTTP/1.0 200 OK\r\nContent-Length: 2\r\n\r\nok");
        }
    });
    let src = format!(
        "(use std.http)
         (let ((cl (client-new unit)))
           (let ((a (post \"{u}\" \"text/plain\" #x\"31\" cl)) (w (sleep 50)))
             (match (Pair a (post \"{u}\" \"text/plain\" #x\"32\" cl))
               ((Pair (Ok (HttpResponse s _ _ _)) (Ok (HttpResponse t _ _ b))) (Right (Pair (Pair s t) b)))
               ((Pair x y) (Left (Pair x y))))))",
        u = srv.url("/")
    );
    assert_eq!(value(&c, &src), "(Right (Pair (Pair 200 200) #x\"6f6b\"))");
    assert_eq!(srv.conns(), 2);
}

/// A request that sends Connection: close itself does not leave its connection to the pool.
#[test]
fn a_request_asking_for_close_is_not_pooled() {
    let c = image();
    let srv = server(each_request(|_, _| ok("ok")));
    let src = format!(
        "(use std.http)
         (match (url-parse \"{u}\")
           ((Err e) (Left e))
           ((Ok url) (let ((cl (client-new unit)) (r (HttpRequest \"GET\" url (Cons (Pair \"Connection\" \"close\") (Nil)) #x\"\")))
             (let ((a (request r cl)) (b (request r cl)))
               (match (Pair a b)
                 ((Pair (Ok (HttpResponse s _ _ _)) (Ok (HttpResponse t _ _ _))) (Right (Pair s t)))
                 (_ (Left (BadUrl))))))))",
        u = srv.url("/")
    );
    assert_eq!(value(&c, &src), "(Right (Pair 200 200))");
    assert_eq!(srv.conns(), 2);
}

/// A warmed pool shared by more tasks than it holds: every request succeeds (no Busy: no two
/// tasks get one connection), at most 4 connections are opened, and the pool ends within
/// pool-per-host.
#[test]
fn tasks_share_a_warmed_pool() {
    let c = image();
    let srv = server(each_request(|_, _| {
        std::thread::sleep(Duration::from_millis(10));
        ok("ok")
    }));
    let src = format!(
        "(use std.http) (use std.list) (use std.task)
         (let ((cl (client-with (None) 5 1000 2)))
           (let ((a (get \"{u}\" cl)) (b (get \"{u}\" cl)))
             (let ((rs (par-map 4 (fn (i) (match (get \"{u}\" cl) ((Ok (HttpResponse s _ _ _)) (show s)) ((Err e) (show e))))
                                (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Nil))))))))
               (match cl ((HttpClient _ _ _ _ m) (Pair rs (with-mutex (fn (xs) (Pair xs (length xs))) m)))))))",
        u = srv.url("/")
    );
    let v = value(&c, &src);
    let rs = "(Cons \"200\" (Cons \"200\" (Cons \"200\" (Cons \"200\" (Nil)))))";
    assert!(v.starts_with(&format!("(Pair {rs} ")), "{v}");
    let idle: usize = v[rs.len() + 7..v.len() - 1].parse().unwrap();
    assert!(idle <= 2, "{v}");
    let n = srv.conns();
    assert!((1..=4).contains(&n), "{n}");
}

/// Dropping the client closes its idle connections: once the first client is gone, the server
/// sees EOF on its connection while the eval is still running (a second client's request
/// asks the server whether it has).
#[test]
fn dropping_the_client_closes_its_idle_connections() {
    let c = image();
    let eof = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let seen = Arc::clone(&eof);
    let srv = server(move |i, s| {
        if i == 0 {
            while read_request(s).is_some() {
                respond(s, &ok("first"));
            }
            seen.store(true, Ordering::SeqCst);
            return;
        }
        if read_request(s).is_some() {
            let deadline = std::time::Instant::now() + WAIT;
            while !seen.load(Ordering::SeqCst) && std::time::Instant::now() < deadline {
                std::thread::sleep(Duration::from_millis(5));
            }
            let said = if seen.load(Ordering::SeqCst) {
                "closed"
            } else {
                "open"
            };
            respond(s, &ok(said));
        }
    });
    let src = format!(
        "(use std.http)
         (let ((a (let ((cl (client-new unit))) (match (get \"{u}\" cl) ((Ok _) 1) ((Err _) 0)))))
           (match (get \"{u}\" (client-new unit))
             ((Ok (HttpResponse _ _ _ b)) (Pair a (bytes->string b)))
             ((Err e) (Pair a (Some (show e))))))",
        u = srv.url("/")
    );
    assert_eq!(value(&c, &src), "(Pair 1 (Some \"closed\"))");
    assert!(eof.load(Ordering::SeqCst));
}

#[test]
fn a_stale_pooled_connection_is_retried_for_head() {
    let c = image();
    let srv = stale_after_one();
    let src = format!(
        "(use std.http)
         (match (url-parse \"{u}\")
           ((Err e) (Left e))
           ((Ok url) (let ((cl (client-new unit)))
             (let ((a (get \"{u}\" cl)))
               (match (request (HttpRequest \"HEAD\" url (Nil) #x\"\") cl)
                 ((Ok (HttpResponse s _ _ b)) (Right (Pair s b)))
                 ((Err e) (Left e)))))))",
        u = srv.url("/")
    );
    assert_eq!(value(&c, &src), "(Right (Pair 200 #x\"\"))");
    assert_eq!(srv.conns(), 2);
}

/// Credentials go with a redirect on the same host and port, and are dropped on one to another
/// host or port (plan A27).
#[test]
fn credentials_are_dropped_on_a_cross_host_redirect() {
    let c = image();
    let heads: Arc<Mutex<Vec<String>>> = Arc::default();
    let log = Arc::clone(&heads);
    let other = server(each_request(move |head, _| {
        log.lock().unwrap().push(head.to_string());
        ok("other")
    }));
    let (srv, seen) = redirector(302, other.url("/there"));
    let (same, same_seen) = redirector(302, "/next".into());
    let call = |url: String| {
        format!(
            "(use std.http)
             (match (url-parse \"{url}\")
               ((Err e) (Left e))
               ((Ok u) (match (request (HttpRequest \"GET\" u (Cons (Pair \"Authorization\" \"Basic eDp5\") (Cons (Pair \"Cookie\" \"s=1\")
                                  (Cons (Pair \"Proxy-Authorization\" \"p\") (Cons (Pair \"X\" \"1\") (Nil))))) #x\"\")
                                (client-new unit))
                 ((Ok (HttpResponse s _ _ _)) (Right s))
                 ((Err e) (Left e)))))"
        )
    };
    assert_eq!(value(&c, &call(srv.url("/start"))), "(Right 200)");
    let first = &seen.lock().unwrap()[0].0;
    assert!(
        has_header(first, "authorization") && has_header(first, "cookie"),
        "{first}"
    );
    let heads = heads.lock().unwrap();
    assert_eq!(heads.len(), 1);
    for h in ["authorization", "cookie", "proxy-authorization"] {
        assert!(!has_header(&heads[0], h), "{h}: {}", heads[0]);
    }
    assert!(has_header(&heads[0], "x"), "{}", heads[0]);
    assert_eq!(value(&c, &call(same.url("/start"))), "(Right 200)");
    let same_seen = same_seen.lock().unwrap();
    assert_eq!(same_seen.len(), 2);
    for h in ["authorization", "cookie", "proxy-authorization"] {
        assert!(has_header(&same_seen[1].0, h), "{h}: {}", same_seen[1].0);
    }
}
