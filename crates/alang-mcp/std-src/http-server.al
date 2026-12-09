; std.http, the server: an incremental HTTP/1.1 request parser, a response head printer, the
; request and response types handlers see, with their builders and accessors, the router,
; middleware, and the connection core (keep-alive, pipelining, limits, timeouts, 100-continue,
; chunked streaming, lingering close) over an internal.Io. Nothing here does io but the io
; shells: files (real-path, file-info and read-file-bytes), recover and log-requests (eprintln),
; and the socket shell (internal.sock-io, http-serve, server-run, server-addr). It shares the
; client's line cutting, header reading and body framing (http.al's internal.cut-line,
; internal.header and internal.body-step). The specs cover the exported terms and the helpers;
; internal.req-step, internal.req-head and internal.req-run, the router's internal.select, wrap,
; timeout-each and the connection core (internal.serve-conn, internal.request-loop,
; internal.answer, internal.send-pieces) are mutated under the laws at the end (the std gate's
; LAW_TARGETS), which run the core on an in-memory internal.Io.
(namespace std.http)
(use std.list)
(use std.option)
(use std.string)
(use std.int)
(use std.net)
(use std.path)
(use std.json)

; ---------------------------------------------------------------- types

; method, path (raw, no query), raw query ("" none), query pairs (decoded), headers (in order),
; body, peer (host, port), minor version (0|1), params.
(data ServerRequest (SrvRequest String String String (List (Pair String String)) (List (Pair String String)) Bytes (Pair String Int) Int (List (Pair String String))))

; A response body: all of it, or a producer the server calls for the next piece until None. The
; producer's row is the handler's (plan A28: div and exn written in).
(data (Body e) (BodyFull Bytes) (BodyChunks (-> Unit (! [div exn | e] (Option Bytes)))))

; status, headers (in order), body.
(data (ServerResponse e) (SrvResponse Int (List (Pair String String)) (Body e)))

; Where the request parser is. ReqHead: in the head; the next \n search starts at scan in the
; buffer, used bytes of earlier lines were taken, lines holds them (last first). ReqBody: the
; head is parsed (the request, with an empty body), the framing, the body so far (a stack of
; pieces, see push-piece) and its length so far (chunked bodies keep it, to check max-body).
(data internal.ReqPhase
  (internal.ReqHead Int Int (List Bytes))
  (internal.ReqBody ServerRequest internal.Frame (List (Pair Int Bytes)) Int))

; max-head, max-body (both at least 0), bytes fed but not yet taken, where it is. Build one
; with request-parser.
(data ReqParser (ReqParser Int Int Bytes internal.ReqPhase))

(data ReqStep (ReqNeedMore ReqParser) (ReqContinue ReqParser) (ReqDone ServerRequest Bytes) (ReqBad Int String) (ReqEof))

; ---------------------------------------------------------------- percent-decoding and queries

; The 256 bytes 0 .. 255 in order: (bytes-slice k (+ k 1) internal.byte-table) is byte k.
(def internal.byte-table #x"000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9fa0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebfc0c1c2c3c4c5c6c7c8c9cacbcccdcecfd0d1d2d3d4d5d6d7d8d9dadbdcdddedfe0e1e2e3e4e5e6e7e8e9eaebecedeeeff0f1f2f3f4f5f6f7f8f9fafbfcfdfeff")

; Test-only: a generated Int as a piece of escaped text and what it decodes to (plus: + is a
; space): an escape %XX of an ASCII byte (hex digits in either case), a +, a % that starts no
; escape, a lower-case letter, or é. No piece can join the next one into an escape.
(def internal.escape-piece (fn (plus n) (let ((k (internal.below n 5)) (b (internal.below (/ n 5) 128)))
  (if (eq k 0) (let ((d (internal.digits 16 b (eq (internal.below (/ n 640) 2) 0))))
                 (Pair (from-chars (Cons #\% (Cons (string-char-at 1 d) (Cons (string-char-at 0 d) (Nil))))) (char->string (int->char b))))
    (if (eq k 1) (Pair "+" (if plus " " "+"))
      (if (eq k 2) (Pair "%g" "%g")
        (if (eq k 3) (let ((c (char->string (int->char (+ 97 (internal.below b 26)))))) (Pair c c))
          (Pair "é" "é"))))))))

(spec internal.percent-decode : (-> Bool String (! [exn] String))
  (prop model (fn (plus ns) (let ((ps (map (fn (n) (internal.escape-piece plus n)) ns)))
    (eq (internal.percent-decode plus (join "" (map (fn (p) (match p ((Pair a _) a))) ps)))
        (join "" (map (fn (p) (match p ((Pair _ b) b))) ps))))))
  (prop examples (fn () (all (fn (x) (match x ((Pair (Pair plus s) r) (eq (internal.percent-decode plus s) r))))
    (Cons (Pair (Pair true "") "") (Cons (Pair (Pair true "a%20b") "a b") (Cons (Pair (Pair false "%41%62") "Ab")
    (Cons (Pair (Pair true "%4a%4A") "JJ") (Cons (Pair (Pair true "%zz") "%zz") (Cons (Pair (Pair true "%") "%")
    (Cons (Pair (Pair true "%4") "%4") (Cons (Pair (Pair true "%%41") "%A") (Cons (Pair (Pair true "%C3%A9") "é")
    (Cons (Pair (Pair true "%e9") "é") (Cons (Pair (Pair true "%FF") "ÿ") (Cons (Pair (Pair true "a+b") "a b")
    (Cons (Pair (Pair false "a+b") "a+b") (Cons (Pair (Pair true "%2B+") "+ ") (Cons (Pair (Pair true "100%") "100%")
    (Cons (Pair (Pair true "%G1") "%G1") (Cons (Pair (Pair true "%1G") "%1G") (Cons (Pair (Pair true "é%41") "éA")
    (Cons (Pair (Pair true "%2f%2F%7e%00") (from-chars (Cons #\/ (Cons #\/ (Cons #\~ (Cons (int->char 0) (Nil)))))))
    (Cons (Pair (Pair false "%2525") "%25") (Cons (Pair (Pair true "%C3%A9%FF") "Ã©ÿ") (Nil))))))))))))))))))))))))))
; s with each %XX (two hex digits, either case) made the byte XX, and with + made a space
; first when plus; a % that starts no escape stays. The bytes are then read as text as
; internal.decode reads them (UTF-8, else ISO 8859-1). An escape never takes a %, so the text
; split at its %s gives the escapes: each piece after the first starts with one or keeps its %.
(def internal.percent-decode : (-> Bool String (! [exn] String)) (fn (plus s)
  (match (split "%" (if plus (replace "+" " " s) s))
    ((Cons first rest)
      (internal.decode (fold (fn (acc part) (bytes-append acc (let ((b (string->bytes part)))
          (match (if (>= (bytes-length b) 2) (Pair (internal.digit 16 (int->char (bytes-get 0 b))) (internal.digit 16 (int->char (bytes-get 1 b)))) (Pair (None) (None)))
            ((Pair (Some x) (Some y)) (let ((k (+ (* 16 x) y))) (bytes-append (bytes-slice k (+ k 1) internal.byte-table) (bytes-slice 2 (bytes-length b) b))))
            (_ (bytes-append #x"25" b))))))
        (string->bytes first) rest)))
    ((Nil) s))))

; Test-only: a generated string as ASCII letters and digits (any other char becomes x).
(def internal.as-word (fn (s) (from-chars (map (fn (c) (if (is-alpha c) (if (< (char->int c) 128) c #\x) (if (is-digit c) c #\x))) (chars s)))))

(spec internal.query-pairs : (-> String (! [exn] (List (Pair String String))))
  (prop plain (fn (ps) (let ((qs (map (fn (p) (match p ((Pair k v) (Pair (string-append "k" (internal.as-word k)) (internal.as-word v))))) ps)))
    (eq (internal.query-pairs (join "&" (map (fn (p) (match p ((Pair k v) (string-append k (string-append "=" v))))) qs))) qs))))
  (prop examples (fn () (all (fn (x) (match x ((Pair q r) (eq (internal.query-pairs q) r))))
    (Cons (Pair "" (Nil))
    (Cons (Pair "a=1&b=%20x+y&&c" (Cons (Pair "a" "1") (Cons (Pair "b" " x y") (Cons (Pair "c" "") (Nil)))))
    (Cons (Pair "&&" (Nil)) (Cons (Pair "=v" (Cons (Pair "" "v") (Nil))) (Cons (Pair "k=" (Cons (Pair "k" "") (Nil)))
    (Cons (Pair "a=b=c" (Cons (Pair "a" "b=c") (Nil))) (Cons (Pair "%3D=%26" (Cons (Pair "=" "&") (Nil)))
    (Cons (Pair "a+b=c+d" (Cons (Pair "a b" "c d") (Nil))) (Cons (Pair "k=%zz" (Cons (Pair "k" "%zz") (Nil)))
    (Cons (Pair "x&y=%C3%A9" (Cons (Pair "x" "") (Cons (Pair "y" "é") (Nil))))
    (Cons (Pair "x+y&z" (Cons (Pair "x y" "") (Cons (Pair "z" "") (Nil))))
    (Nil))))))))))))))))
; A raw query as (Pair key value)s in order: split on &, empty items skipped, each k=v (at the
; first =) or k (value ""), + as a space and percent-decoded.
(def internal.query-pairs : (-> String (! [exn] (List (Pair String String)))) (fn (q)
  (map (fn (item) (match (string-find "=" item)
         ((Some i) (Pair (internal.percent-decode true (substring 0 i item)) (internal.percent-decode true (substring (+ i 1) (string-length item) item))))
         ((None) (Pair (internal.percent-decode true item) ""))))
       (filter (fn (x) (not (eq x ""))) (split "&" q)))))

; ---------------------------------------------------------------- the request line

(spec internal.request-line : (-> Bytes (! [exn] (Result (Pair String (Pair String Int)) Int)))
  (prop generated (fn (m ps v) (let ((meth (internal.as-token m)) (path (internal.as-path ps)) (d (internal.below v 10)))
    (eq (internal.request-line (string->bytes (string-append meth (string-append " " (string-append path (string-append " HTTP/1." (from-int d)))))))
        (Ok (Pair meth (Pair path (if (eq d 0) 0 1))))))))
  (prop examples (fn () (all (fn (x) (match x ((Pair s r) (eq (internal.request-line (string->bytes s)) r))))
    (Cons (Pair "GET / HTTP/1.1" (Ok (Pair "GET" (Pair "/" 1)))) (Cons (Pair "GET / HTTP/1.0" (Ok (Pair "GET" (Pair "/" 0))))
    (Cons (Pair "GET / HTTP/1.9" (Ok (Pair "GET" (Pair "/" 1)))) (Cons (Pair "OPTIONS * HTTP/1.1" (Ok (Pair "OPTIONS" (Pair "*" 1))))
    (Cons (Pair "M-SEARCH /a?b=c HTTP/1.1" (Ok (Pair "M-SEARCH" (Pair "/a?b=c" 1))))
    (Cons (Pair "GET http://x:8/a?b HTTP/1.1" (Ok (Pair "GET" (Pair "http://x:8/a?b" 1))))
    (Cons (Pair "GET /é HTTP/1.1" (Ok (Pair "GET" (Pair "/é" 1)))) (Cons (Pair "G@T / HTTP/1.1" (Err 400))
    (Cons (Pair "GET  / HTTP/1.1" (Err 400)) (Cons (Pair "GET  HTTP/1.1" (Err 400)) (Cons (Pair "GET / HTTP/2.0" (Err 505)) (Cons (Pair "GET / HTTP/0.9" (Err 505))
    (Cons (Pair "GET / HTTP/1.1 " (Err 400)) (Cons (Pair "GET / http/1.1" (Err 400)) (Cons (Pair "GET /a b HTTP/1.1" (Err 400))
    (Cons (Pair "GET / HTTP/1.x" (Err 400)) (Cons (Pair "GET / HTTP/x.1" (Err 400)) (Cons (Pair "GET / HTTP/1,1" (Err 400))
    (Cons (Pair "GET / HTTP/11" (Err 400)) (Cons (Pair "GET / HTTP/1.10" (Err 400)) (Cons (Pair "GET / XTTP/1.1" (Err 400))
    (Cons (Pair "GET / HTTP/2.x" (Err 400)) (Cons (Pair "" (Err 400)) (Cons (Pair "GET" (Err 400)) (Cons (Pair "GET /" (Err 400))
    (Cons (Pair " / HTTP/1.1" (Err 400)) (Cons (Pair "GET\t/ HTTP/1.1" (Err 400)) (Cons (Pair "GET / HTTP/1.1\r" (Err 400))
    (Cons (Pair (string-append "GET /" (string-append (char->string (int->char 1)) " HTTP/1.1")) (Err 400))
    (Cons (Pair (string-append "GET /" (string-append (char->string (int->char 127)) " HTTP/1.1")) (Err 400))
    (Cons (Pair "é / HTTP/1.1" (Err 400)) (Cons (Pair "GET / HTTP/1/1" (Err 400)) (Cons (Pair "GET / HTTP/:.1" (Err 400))
    (Nil))))))))))))))))))))))))))))))))))))))
; "METHOD SP TARGET SP HTTP/D.D" as (Pair method (Pair target minor)), or the status that
; refuses it: the method one or more tchars, the target non-empty with no control byte, space
; or DEL (400 else); the version HTTP/1.0 (minor 0) or HTTP/1.D for another digit D (minor 1),
; HTTP/D.D with another major digit 505, anything else 400.
(def internal.request-line : (-> Bytes (! [exn] (Result (Pair String (Pair String Int)) Int))) (fn (l)
  (match (internal.index-from l 32 0)
    ((None) (Err 400))
    ((Some i) (match (internal.index-from l 32 (+ i 1))
      ((None) (Err 400))
      ((Some j) (let ((m (internal.decode (bytes-slice 0 i l))) (t (internal.decode (bytes-slice (+ i 1) j l))) (v (bytes-slice (+ j 1) (bytes-length l) l)))
        (if (if (internal.token? m) (if (eq t "") false (all internal.target-char? (chars t))) false)
          (if (if (eq (bytes-length v) 8) (if (eq (bytes-slice 0 5 v) (string->bytes "HTTP/")) (eq (bytes-get 6 v) 46) false) false)
            (match (Pair (internal.digit-at v 5) (internal.digit-at v 7))
              ((Pair (Some a) (Some b)) (if (eq a 1) (Ok (Pair m (Pair t (if (eq b 0) 0 1)))) (Err 505)))
              (_ (Err 400)))
            (Err 400))
          (Err 400)))))))))

; Test-only: a generated string as a query ("" stays "", else as internal.as-seg).
(def internal.as-query (fn (q) (if (eq q "") "" (internal.as-seg q))))

(spec internal.request-target : (-> String String (! [exn] (Result (Pair (Option String) (Pair String String)) Unit)))
  (prop forms (fn (sec ps q) (let ((path (internal.as-path ps)) (qq (internal.as-query q)))
    (if (eq (internal.request-target "GET" (internal.target path qq)) (Ok (Pair (None) (Pair path qq))))
        (eq (internal.request-target "PUT" (url-show (internal.url-of (if sec (internal.Https) (internal.Http)) "h" 80 path qq)))
            (Ok (Pair (Some (if sec "h:80" "h")) (Pair path qq))))
        false))))
  (prop examples (fn () (let ((origin (fn (path q) (Ok (Pair (None) (Pair path q))))) (abs (fn (a path q) (Ok (Pair (Some a) (Pair path q))))))
    (all (fn (x) (match x ((Pair (Pair m t) r) (eq (internal.request-target m t) r))))
    (Cons (Pair (Pair "GET" "/") (origin "/" "")) (Cons (Pair (Pair "GET" "/a?b=c?d") (origin "/a" "b=c?d"))
    (Cons (Pair (Pair "GET" "/a?") (origin "/a" "")) (Cons (Pair (Pair "OPTIONS" "*") (origin "*" ""))
    (Cons (Pair (Pair "GET" "*") (Err unit)) (Cons (Pair (Pair "options" "*") (Err unit)) (Cons (Pair (Pair "OPTIONS" "/x") (origin "/x" ""))
    (Cons (Pair (Pair "GET" "http://x:8/a?b") (abs "x:8" "/a" "b")) (Cons (Pair (Pair "GET" "HTTPS://x/a") (abs "x" "/a" ""))
    (Cons (Pair (Pair "GET" "http://x") (abs "x" "/" "")) (Cons (Pair (Pair "GET" "http://x:80/") (abs "x" "/" ""))
    (Cons (Pair (Pair "GET" "http://x:443/") (abs "x:443" "/" "")) (Cons (Pair (Pair "GET" "https://x:80/") (abs "x:80" "/" ""))
    (Cons (Pair (Pair "GET" "http://[::1]:8/a") (abs "[::1]:8" "/a" "")) (Cons (Pair (Pair "GET" "http://[::1]/") (abs "[::1]" "/" ""))
    (Cons (Pair (Pair "GET" "ftp://x/") (Err unit)) (Cons (Pair (Pair "GET" "x") (Err unit))
    (Cons (Pair (Pair "CONNECT" "h:443") (Err unit)) (Cons (Pair (Pair "GET" "") (Err unit)) (Cons (Pair (Pair "GET" "*x") (Err unit))
    (Cons (Pair (Pair "GET" "//x/a") (origin "//x/a" "")) (Cons (Pair (Pair "OPTIONS" "http://x/*") (abs "x" "/*" ""))
    (Cons (Pair (Pair "GET" "/a#b") (Err unit)) (Cons (Pair (Pair "GET" "http://x/a#b") (Err unit)) (Cons (Pair (Pair "GET" "/a?b#") (Err unit))
    (Cons (Pair (Pair "OPTIONS" "*#") (Err unit))
    (Nil))))))))))))))))))))))))))))))))
; A request target as (Pair authority (Pair path query)) (RFC 9112 §3.2): origin-form
; "/path?query" and "*" (for OPTIONS only) have no authority; absolute-form "http://…" or
; "https://…" is read by url-parse, keeping its path and query, and its authority is
; host[:port] as the Host header writes it (internal.host-port: an IPv6 host in brackets, the
; port when it is not the scheme's default; url-parse does not say whether the port was
; written, so "http://x:80/" is "x"). A target holding a # (a fragment, which a client never
; sends) is (Err unit) in every form, as is anything else.
(def internal.request-target : (-> String String (! [exn] (Result (Pair (Option String) (Pair String String)) Unit))) (fn (m t)
  (if (is-some (string-find "#" t)) (Err unit)
    (if (eq t "*") (if (eq m "OPTIONS") (Ok (Pair (None) (Pair "*" ""))) (Err unit))
      (if (starts-with "/" t) (Ok (Pair (None) (internal.split-target t)))
        (match (url-parse t)
          ((Ok u) (internal.parts u (fn (sc h port path q) (Ok (Pair (Some (internal.host-port h port (internal.default-port sc))) (Pair path q))))))
          ((Err _) (Err unit))))))))

; ---------------------------------------------------------------- framing and the head

(spec internal.req-framing : (-> Int (List (Pair String String)) (! [exn] (Result internal.Frame Int)))
  (prop examples (fn () (all (fn (x) (match x ((Pair hs r) (eq (internal.req-framing 9 hs) r))))
    (Cons (Pair (Nil) (Ok (internal.Sized 0))) (Cons (Pair (Cons (Pair "X" "1") (Nil)) (Ok (internal.Sized 0)))
    (Cons (Pair (internal.cl "5") (Ok (internal.Sized 5))) (Cons (Pair (internal.cl "9") (Ok (internal.Sized 9)))
    (Cons (Pair (internal.cl "10") (Err 413)) (Cons (Pair (internal.cl "99999999999999999999") (Err 413))
    (Cons (Pair (internal.cl "x") (Err 400)) (Cons (Pair (internal.cl "") (Err 400)) (Cons (Pair (internal.cl "-1") (Err 400))
    (Cons (Pair (internal.cl "2, 2") (Ok (internal.Sized 2))) (Cons (Pair (internal.cl "1, 2") (Err 400))
    (Cons (Pair (Cons (Pair "content-length" "1") (internal.cl "2")) (Err 400)) (Cons (Pair (Cons (Pair "content-length" "2") (internal.cl "2")) (Ok (internal.Sized 2)))
    (Cons (Pair internal.chunked (Ok (internal.ChunkLine 0))) (Cons (Pair (Cons (Pair "transfer-encoding" "gzip, Chunked") (Nil)) (Ok (internal.ChunkLine 0)))
    (Cons (Pair (Cons (Pair "Transfer-Encoding" "gzip") (Nil)) (Err 501)) (Cons (Pair (Cons (Pair "Transfer-Encoding" "chunked, gzip") (Nil)) (Err 501))
    (Cons (Pair (Cons (Pair "Transfer-Encoding" "") (Nil)) (Err 400)) (Cons (Pair (append internal.chunked (internal.cl "1")) (Err 400))
    (Cons (Pair (Cons (Pair "content-length" "1") internal.chunked) (Err 400)) (Cons (Pair (Cons (Pair "TRANSFER-ENCODING" "") (internal.cl "1")) (Err 400))
    (Cons (Pair (Cons (Pair "Transfer-Encoding" "gzip") (internal.cl "1")) (Err 400))
    (Nil)))))))))))))))))))))))))))
; A request body's framing (RFC 9112 §6), with max-body mx, or the status that refuses it:
; Transfer-Encoding and Content-Length together 400; chunked when it is the last transfer
; coding, 501 under any other, 400 for a Transfer-Encoding with no coding; else every
; Content-Length a decimal and all equal (400 else), over mx 413; else no body.
(def internal.req-framing : (-> Int (List (Pair String String)) (! [exn] (Result internal.Frame Int))) (fn (mx hs)
  (let ((te (is-some (nth 0 (internal.fields hs "transfer-encoding")))) (cls (internal.fields hs "content-length")))
    (if (if te (is-some (nth 0 cls)) false) (Err 400)
      (match (internal.te-framing hs)
        ((Some (Ok fr)) (Ok fr))
        ((Some (Err _)) (Err 501))
        ((None) (if te (Err 400)
          (match (internal.sized mx cls)
            ((Ok (internal.UntilClose)) (Ok (internal.Sized 0)))
            ((Ok fr) (Ok fr))
            ((Err (HttpTooLarge)) (Err 413))
            ((Err _) (Err 400))))))))))

(spec internal.with-authority : (-> String (List (Pair String String)) (! [exn] (List (Pair String String))))
  (prop examples (fn () (all (fn (x) (match x ((Pair hs r) (eq (internal.with-authority "a:8" hs) r))))
    (Cons (Pair (Nil) (Cons (Pair "Host" "a:8") (Nil)))
    (Cons (Pair (Cons (Pair "X" "1") (Nil)) (Cons (Pair "X" "1") (Cons (Pair "Host" "a:8") (Nil))))
    (Cons (Pair (Cons (Pair "X" "1") (Cons (Pair "hOsT" "o") (Cons (Pair "Y" "2") (Nil)))) (Cons (Pair "X" "1") (Cons (Pair "hOsT" "a:8") (Cons (Pair "Y" "2") (Nil)))))
    (Cons (Pair (Cons (Pair "Host" "o") (Cons (Pair "host" "p, q") (Nil))) (Cons (Pair "Host" "a:8") (Cons (Pair "host" "a:8") (Nil))))
    (Cons (Pair (Cons (Pair "Host" "") (Nil)) (Cons (Pair "Host" "a:8") (Nil)))
    (Cons (Pair (Cons (Pair "Host" "") (Cons (Pair "X" "1") (Cons (Pair "HOST" "o") (Nil)))) (Cons (Pair "Host" "a:8") (Cons (Pair "X" "1") (Cons (Pair "HOST" "a:8") (Nil)))))
    (Cons (Pair (Cons (Pair "Hosts" "o") (Cons (Pair "hos" "o") (Nil))) (Cons (Pair "Hosts" "o") (Cons (Pair "hos" "o") (Cons (Pair "Host" "a:8") (Nil)))))
    (Nil))))))))))))
; Headers hs with an absolute-form target's authority a as Host (RFC 9112 §3.2.2): every header
; named Host in any case gets the value a, keeping its place and its name as received; when
; there is none, (Pair "Host" a) is appended. internal.req-head and make-request share it. The
; parser counts Host fields with internal.fields, which gives an empty value one field "", so
; an empty Host header counts there too and both replace it alike.
(def internal.with-authority : (-> String (List (Pair String String)) (! [exn] (List (Pair String String)))) (fn (a hs)
  (let ((host? (fn (h) (match h ((Pair k _) (eq (internal.lower k) "host"))))))
    (if (any host? hs) (map (fn (h) (if (host? h) (match h ((Pair k _) (Pair k a))) h)) hs)
      (append hs (Cons (Pair "Host" a) (Nil)))))))

; The request line l and the header lines hls as the request, with an empty body, and its
; framing, with max-body mx; or (Pair status reason): the request line (internal.request-line),
; the target (internal.request-target), each header line (internal.header; obs-fold is refused,
; as a line starting with a space or tab has no name), exactly one Host field for HTTP/1.1 and
; at most one for HTTP/1.0 (counted as internal.fields counts them, so "Host: a, b" is two), no
; Transfer-Encoding on HTTP/1.0 (RFC 9112 §6.1: "bad framing"), then the framing
; (internal.req-framing). An absolute-form target's authority replaces the Host header's value,
; in its place and under its name as received (RFC 9112 §3.2.2: the server ignores the Host it
; received), or is added as a last header "Host" to an HTTP/1.0 request that sent none
; (internal.with-authority).
(def internal.req-head : (-> Int Bytes (List Bytes) (! [exn] (Result (Pair ServerRequest internal.Frame) (Pair Int String)))) (fn (mx l hls)
  (match (internal.request-line l)
    ((Err c) (Err (Pair c (if (eq c 505) "http version not supported" "bad request line"))))
    ((Ok (Pair m (Pair t minor))) (match (internal.request-target m t)
      ((Err _) (Err (Pair 400 "bad request target")))
      ((Ok (Pair auth (Pair path q))) (match (option-map reverse (fold (fn (acc x) (option-bind (fn (hs) (option-map (fn (h) (Cons h hs)) (internal.header x))) acc)) (Some (Nil)) hls))
        ((None) (Err (Pair 400 "bad header")))
        ((Some hs) (let ((hosts (length (internal.fields hs "host"))))
          (if (if (eq minor 1) (eq hosts 1) (< hosts 2))
            (if (if (eq minor 0) (is-some (nth 0 (internal.fields hs "transfer-encoding"))) false) (Err (Pair 400 "bad framing"))
              (match (internal.req-framing mx hs)
                ((Err c) (Err (Pair c (if (eq c 413) "body too large" (if (eq c 501) "unsupported transfer-encoding" "bad framing")))))
                ((Ok fr) (let ((hs2 (match auth ((None) hs) ((Some a) (internal.with-authority a hs)))))
                  (Ok (Pair (SrvRequest m path q (internal.query-pairs q) hs2 #x"" (Pair "" 0) minor (Nil)) fr))))))
            (Err (Pair 400 "missing or repeated host"))))))))))))

; ---------------------------------------------------------------- the request parser

; One step of the parser: (Left p), it took at least one byte and goes on from p; (Right s), it
; stops with s (ReqNeedMore when the bytes it holds decide nothing more). Empty lines before the
; request line are skipped (RFC 9112 §2.2), counted against max-head like the head's lines. At
; the end of the head it stops with ReqContinue when the request is HTTP/1.1, has Expect:
; 100-continue (any case), a body is expected, and no body byte has arrived.
(def internal.req-step : (-> ReqParser (! [exn] (Either ReqParser ReqStep))) (fn (p) (match p ((ReqParser mh mb buf ph)
  (let ((n (bytes-length buf)) (wait (fn (ph2) (Right (ReqNeedMore (ReqParser mh mb buf ph2))))))
    (match ph
      ((internal.ReqHead scan used lines) (match (internal.cut-line buf scan (- mh used))
        ((None) (wait (internal.ReqHead n used lines)))
        ((Some (Err _)) (Right (ReqBad 431 "head too large")))
        ((Some (Ok (Pair l rest))) (let ((u (+ used (- n (bytes-length rest)))))
          (if (> (bytes-length l) 0) (Left (ReqParser mh mb rest (internal.ReqHead 0 u (Cons l lines))))
            (match (reverse lines)
              ((Nil) (Left (ReqParser mh mb rest (internal.ReqHead 0 u (Nil)))))
              ((Cons first hls) (match (internal.req-head mb first hls)
              ((Err (Pair code why)) (Right (ReqBad code why)))
              ((Ok (Pair req fr)) (let ((q (ReqParser mh mb rest (internal.ReqBody req fr (Nil) 0))))
                (match req ((SrvRequest _ _ _ _ hs _ _ minor _)
                  (if (if (eq (bytes-length rest) 0) (if (eq minor 1) (if (eq fr (internal.Sized 0)) false
                        (eq (option-map internal.lower (header-get "expect" hs)) (Some "100-continue"))) false) false)
                    (Right (ReqContinue q))
                    (Left q))))))))))))))
      ((internal.ReqBody req fr st total) (match (internal.body-step mb mh fr st total buf)
        ((internal.BodyGo b fr2 st2 t2) (Left (ReqParser mh mb b (internal.ReqBody req fr2 st2 t2))))
        ((internal.BodyWait fr2) (wait (internal.ReqBody req fr2 st total)))
        ((internal.BodyEnd body rest) (Right (ReqDone (match req ((SrvRequest m path q qs hs _ peer v ps) (SrvRequest m path q qs hs body peer v ps))) rest)))
        ((internal.BodyBad m) (Right (ReqBad 400 m)))
        ((internal.BodyTooLarge) (Right (ReqBad 413 "body too large")))))))))))

; Steps until the parser stops.
(def internal.req-run : (-> ReqParser (! [exn div] ReqStep)) (fn (p) (match (internal.req-step p) ((Left q) (internal.req-run q)) ((Right s) s))))
(assume-total internal.req-run)

(spec request-parser : (-> Int Int (! [] ReqParser))
  (prop examples (fn () (all (fn (x) (match x ((Pair (Pair h b) r) (eq (request-parser h b) r))))
    (Cons (Pair (Pair 5 6) (ReqParser 5 6 #x"" (internal.ReqHead 0 0 (Nil))))
    (Cons (Pair (Pair -1 7) (ReqParser 0 7 #x"" (internal.ReqHead 0 0 (Nil))))
    (Cons (Pair (Pair 7 -3) (ReqParser 7 0 #x"" (internal.ReqHead 0 0 (Nil))))
    (Cons (Pair (Pair 1 1) (ReqParser 1 1 #x"" (internal.ReqHead 0 0 (Nil))))
    (Nil)))))))))
(def request-parser : (-> Int Int (! [] ReqParser)) (fn (max-head max-body) (ReqParser (max 0 max-head) (max 0 max-body) #x"" (internal.ReqHead 0 0 (Nil)))))

(spec parse-request : (-> Bytes ReqParser (! [exn] ReqStep))
  (prop generated (fn (n ps q hs body extra cuts) (internal.requests-agree parse-request n ps q hs body extra cuts)))
  (prop chunked (fn (n hs body cuts trailers lf) (internal.chunked-requests-agree parse-request n hs body cuts trailers lf)))
  (prop request-lines (fn () (all (fn (x) x) (internal.req-line-examples parse-request true))))
  (prop hosts (fn () (all (fn (x) x) (internal.req-host-examples parse-request true))))
  (prop framing (fn () (all (fn (x) x) (internal.req-framing-examples parse-request true))))
  (prop limits (fn () (all (fn (x) x) (internal.req-limit-examples parse-request true))))
  (prop continue (fn () (all (fn (x) x) (internal.req-continue-examples parse-request true))))
  (prop eof (fn () (all (fn (x) x) (internal.req-eof-examples parse-request true))))
  (prop headers (fn () (all (fn (x) x) (internal.req-header-examples parse-request true))))
  (prop query (fn () (all (fn (x) x) (internal.req-query-examples parse-request true))))
  (prop waits (fn () (all (fn (x) x) (internal.req-wait-examples parse-request)))))
(def parse-request : (-> Bytes ReqParser (! [exn] ReqStep)) (fn (chunk p) (match p ((ReqParser mh mb buf ph)
  (if (eq (bytes-length chunk) 0)
    (if (match ph ((internal.ReqHead _ _ (Nil)) (eq (bytes-length buf) 0)) (_ false)) (ReqEof) (ReqBad 400 "connection closed early"))
    (internal.req-run (ReqParser mh mb (bytes-append buf chunk) ph)))))))

; ---------------------------------------------------------------- the response head

(spec internal.reason : (-> Int (! [] String))
  (prop examples (fn () (all (fn (x) (match x ((Pair c r) (eq (internal.reason c) r))))
  (Cons (Pair 100 "Continue") (Cons (Pair 101 "Switching Protocols") (Cons (Pair 200 "OK")
  (Cons (Pair 201 "Created") (Cons (Pair 202 "Accepted") (Cons (Pair 204 "No Content")
  (Cons (Pair 206 "Partial Content") (Cons (Pair 301 "Moved Permanently") (Cons (Pair 302 "Found")
  (Cons (Pair 303 "See Other") (Cons (Pair 304 "Not Modified")
  (Cons (Pair 307 "Temporary Redirect") (Cons (Pair 308 "Permanent Redirect")
  (Cons (Pair 400 "Bad Request") (Cons (Pair 401 "Unauthorized") (Cons (Pair 403 "Forbidden")
  (Cons (Pair 404 "Not Found") (Cons (Pair 405 "Method Not Allowed")
  (Cons (Pair 406 "Not Acceptable") (Cons (Pair 408 "Request Timeout") (Cons (Pair 409 "Conflict")
  (Cons (Pair 410 "Gone") (Cons (Pair 411 "Length Required") (Cons (Pair 413 "Content Too Large")
  (Cons (Pair 414 "URI Too Long") (Cons (Pair 415 "Unsupported Media Type")
  (Cons (Pair 416 "Range Not Satisfiable") (Cons (Pair 417 "Expectation Failed")
  (Cons (Pair 418 "I'm a teapot") (Cons (Pair 422 "Unprocessable Content")
  (Cons (Pair 426 "Upgrade Required") (Cons (Pair 428 "Precondition Required")
  (Cons (Pair 429 "Too Many Requests") (Cons (Pair 431 "Request Header Fields Too Large")
  (Cons (Pair 500 "Internal Server Error") (Cons (Pair 501 "Not Implemented")
  (Cons (Pair 502 "Bad Gateway") (Cons (Pair 503 "Service Unavailable")
  (Cons (Pair 504 "Gateway Timeout") (Cons (Pair 505 "HTTP Version Not Supported")
  (Cons (Pair 0 "") (Cons (Pair 99 "") (Cons (Pair 102 "") (Cons (Pair 199 "") (Cons (Pair 203 "")
  (Cons (Pair 205 "") (Cons (Pair 299 "") (Cons (Pair 305 "") (Cons (Pair 412 "")
  (Cons (Pair 600 "") (Cons (Pair -1 "") (Cons (Pair 1000 "") (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
; The reason phrase the server writes for status c (RFC 9110 §15; 418 from RFC 2324), "" for a
; status not in the table.
(def internal.reason : (-> Int (! [] String)) (fn (c) (match (find (fn (x) (match x ((Pair k _) (eq k c))))
  (Cons (Pair 100 "Continue") (Cons (Pair 101 "Switching Protocols") (Cons (Pair 200 "OK")
  (Cons (Pair 201 "Created") (Cons (Pair 202 "Accepted") (Cons (Pair 204 "No Content")
  (Cons (Pair 206 "Partial Content") (Cons (Pair 301 "Moved Permanently") (Cons (Pair 302 "Found")
  (Cons (Pair 303 "See Other") (Cons (Pair 304 "Not Modified")
  (Cons (Pair 307 "Temporary Redirect") (Cons (Pair 308 "Permanent Redirect")
  (Cons (Pair 400 "Bad Request") (Cons (Pair 401 "Unauthorized") (Cons (Pair 403 "Forbidden")
  (Cons (Pair 404 "Not Found") (Cons (Pair 405 "Method Not Allowed")
  (Cons (Pair 406 "Not Acceptable") (Cons (Pair 408 "Request Timeout") (Cons (Pair 409 "Conflict")
  (Cons (Pair 410 "Gone") (Cons (Pair 411 "Length Required") (Cons (Pair 413 "Content Too Large")
  (Cons (Pair 414 "URI Too Long") (Cons (Pair 415 "Unsupported Media Type")
  (Cons (Pair 416 "Range Not Satisfiable") (Cons (Pair 417 "Expectation Failed")
  (Cons (Pair 418 "I'm a teapot") (Cons (Pair 422 "Unprocessable Content")
  (Cons (Pair 426 "Upgrade Required") (Cons (Pair 428 "Precondition Required")
  (Cons (Pair 429 "Too Many Requests") (Cons (Pair 431 "Request Header Fields Too Large")
  (Cons (Pair 500 "Internal Server Error") (Cons (Pair 501 "Not Implemented")
  (Cons (Pair 502 "Bad Gateway") (Cons (Pair 503 "Service Unavailable")
  (Cons (Pair 504 "Gateway Timeout") (Cons (Pair 505 "HTTP Version Not Supported") (Nil))))))))))))))))))))))))))))))))))))))))))
  ((Some (Pair _ r)) r)
  ((None) ""))))

(spec internal.clean-value? : (-> String (! [exn] Bool))
  (prop examples (fn () (all (fn (x) (match x ((Pair s r) (eq (internal.clean-value? s) r))))
    (Cons (Pair "" true) (Cons (Pair "a b\té" true) (Cons (Pair "a\r" false) (Cons (Pair "\n" false)
    (Cons (Pair (char->string (int->char 0)) false) (Cons (Pair (string-append "x" (char->string (int->char 127))) false)
    (Cons (Pair (char->string (int->char 31)) false) (Cons (Pair (char->string (int->char 1)) false) (Nil)))))))))))))
; Whether header value v may be sent: no control byte but tab, and no DEL (internal.value-char?).
(def internal.clean-value? : (-> String (! [exn] Bool)) (fn (v) (all internal.value-char? (chars v))))

(spec internal.encode-head : (-> Int (List (Pair String String)) (! [exn] Bytes))
  (prop parses-back (fn (n hs) (let ((c (+ 200 (internal.below n 400)))
                                     (hs2 (map (fn (p) (match p ((Pair k v) (Pair (internal.as-token k) (string-append "<" (string-append (internal.as-value v) ">")))))) (take 4 hs))))
    (eq (parse-response (internal.encode-head c hs2) (response-parser "HEAD" 0)) (HttpDone (HttpResponse c (internal.reason c) hs2 #x"") #x"")))))
  (prop examples (fn () (all (fn (x) (match x ((Pair (Pair c hs) s) (eq (internal.encode-head c hs) (string->bytes s)))))
    (Cons (Pair (Pair 200 (Nil)) "HTTP/1.1 200 OK\r\n\r\n")
    (Cons (Pair (Pair 404 (Cons (Pair "Content-Type" "text/plain") (Cons (Pair "X" "1") (Nil)))) "HTTP/1.1 404 Not Found\r\nContent-Type: text/plain\r\nX: 1\r\n\r\n")
    (Cons (Pair (Pair 299 (Nil)) "HTTP/1.1 299 \r\n\r\n") (Cons (Pair (Pair 100 (Nil)) "HTTP/1.1 100 Continue\r\n\r\n")
    (Cons (Pair (Pair 204 (Cons (Pair "X" "") (Nil))) "HTTP/1.1 204 No Content\r\nX: \r\n\r\n")
    (Nil))))))))))
; "HTTP/1.1 c reason\r\n", each header as "name: value\r\n", then "\r\n": the head of a response
; with status c and the final header list hs (the caller has decided the framing headers and
; checked the names and values).
(def internal.encode-head : (-> Int (List (Pair String String)) (! [exn] Bytes)) (fn (c hs)
  (string->bytes (string-append
    (join "" (map (fn (l) (string-append l "\r\n"))
                  (Cons (string-append "HTTP/1.1 " (string-append (from-int c) (string-append " " (internal.reason c))))
                        (map (fn (p) (match p ((Pair k v) (string-append k (string-append ": " v))))) hs))))
    "\r\n"))))

; ---------------------------------------------------------------- responses

; Test-only: a response body's bytes: Full's, or the pieces a Chunks producer gives, joined,
; until it gives None or has been called n times.
(def internal.first-pieces (fn (n r) (match r ((SrvResponse _ _ body) (match body
  ((BodyFull b) b)
  ((BodyChunks f) (match (fold (fn (acc i) (match acc ((Pair done b) (if done acc (match (f unit) ((None) (Pair true b)) ((Some x) (Pair false (bytes-append b x))))))))
                               (Pair false #x"") (range 0 n))
                    ((Pair _ b) b))))))))
; Test-only: a response body's bytes (internal.first-pieces, at most 1000 calls).
(def internal.body-bytes (fn (r) (internal.first-pieces 1000 r)))
; Test-only: whether response r has status c, headers hs and body bytes b.
(def internal.resp-is (fn (r c hs b) (all (fn (x) x) (Cons (eq (resp-status r) c) (Cons (eq (resp-headers r) hs) (Cons (eq (internal.body-bytes r) b) (Nil)))))))
; Test-only: a producer giving the pieces xs in order, then None, through a Ref.
(def internal.pieces (fn (xs) (let ((st (ref xs)))
  (fn () (match (ref-get st) ((Nil) (None)) ((Cons x rest) (let ((u (ref-set! rest st))) (Some x))))))))
; Test-only: whether a catch-fault result is a panic.
(def internal.panicked? (fn (r) (match r ((Err (Pair c _)) (eq c "eval.panic")) (_ false))))
; Test-only: the Content-Type header text and html give, for type t.
(def internal.text-type (fn (t) (Cons (Pair "Content-Type" (string-append t "; charset=utf-8")) (Nil))))

(spec status : (forall (e) (-> Int (! [] (ServerResponse e))))
  (prop empty (fn (c) (internal.resp-is (status c) c (Nil) #x""))))
; (status code): no headers, an empty body.
(def status : (forall (e) (-> Int (! [] (ServerResponse e)))) (fn (code) (SrvResponse code (Nil) (BodyFull #x""))))

(spec text : (forall (e) (-> Int String (! [] (ServerResponse e))))
  (prop plain (fn (c s) (internal.resp-is (text c s) c (internal.text-type "text/plain") (string->bytes s))))
  (prop examples (fn () (internal.resp-is (text 201 "é") 201 (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil)) #x"c3a9"))))
(def text : (forall (e) (-> Int String (! [] (ServerResponse e)))) (fn (code s)
  (bytes code "text/plain; charset=utf-8" (string->bytes s))))

(spec html : (forall (e) (-> Int String (! [] (ServerResponse e))))
  (prop page (fn (c s) (internal.resp-is (html c s) c (internal.text-type "text/html") (string->bytes s))))
  (prop examples (fn () (internal.resp-is (html 200 "<p>") 200 (Cons (Pair "Content-Type" "text/html; charset=utf-8") (Nil)) #x"3c703e"))))
(def html : (forall (e) (-> Int String (! [] (ServerResponse e)))) (fn (code s)
  (bytes code "text/html; charset=utf-8" (string->bytes s))))

(spec ok : (forall (e) (-> String (! [] (ServerResponse e))))
  (prop text-200 (fn (s) (internal.resp-is (ok s) 200 (internal.text-type "text/plain") (string->bytes s)))))
(def ok : (forall (e) (-> String (! [] (ServerResponse e)))) (fn (s) (text 200 s)))

(spec not-found : (forall (e) (ServerResponse e))
  (prop examples (fn () (internal.resp-is not-found 404 (internal.text-type "text/plain") (string->bytes "Not Found")))))
; (text 404 "Not Found") written out: #x"4e6f7420466f756e64" is "Not Found". A def with a
; polymorphic type must be a value (type.value_restriction), so the body is constructors and
; literals only: no call to text or string->bytes.
(def not-found : (forall (e) (ServerResponse e))
  (SrvResponse 404 (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil)) (BodyFull #x"4e6f7420466f756e64")))

(spec bytes : (forall (e) (-> Int String Bytes (! [] (ServerResponse e))))
  (prop typed (fn (c t b) (internal.resp-is (bytes c t b) c (Cons (Pair "Content-Type" t) (Nil)) b))))
(def bytes : (forall (e) (-> Int String Bytes (! [] (ServerResponse e)))) (fn (code ctype b)
  (SrvResponse code (Cons (Pair "Content-Type" ctype) (Nil)) (BodyFull b))))

; A spec's properties see e at [], so their producers are pure: pieces takes the first 3 pieces
; of one that never ends, none empty; internal.stream-pieces (a law) gives stream a producer
; that keeps its place in a Ref.
(spec stream : (forall (e) (-> Int String (-> Unit (! [div exn | e] (Option Bytes))) (! [] (ServerResponse e))))
  (prop empty (fn (c t) (internal.resp-is (stream c t (fn () (None))) c (Cons (Pair "Content-Type" t) (Nil)) #x"")))
  (prop pieces (fn (c b) (let ((p (bytes-append #x"00" b)))
    (let ((r (stream c "x/y" (fn () (Some p)))))
      (if (eq (resp-status r) c) (if (eq (resp-headers r) (Cons (Pair "Content-Type" "x/y") (Nil))) (eq (internal.first-pieces 3 r) (bytes-append p (bytes-append p p))) false) false)))))
  (prop examples (fn () (internal.resp-is (stream 200 "text/event-stream" (fn () (None))) 200 (Cons (Pair "Content-Type" "text/event-stream") (Nil)) #x""))))
(def stream : (forall (e) (-> Int String (-> Unit (! [div exn | e] (Option Bytes))) (! [] (ServerResponse e)))) (fn (code ctype producer)
  (SrvResponse code (Cons (Pair "Content-Type" ctype) (Nil)) (BodyChunks producer))))

; Test-only: the response json gives when it cannot print its value.
(def internal.json-500 (fn (r) (internal.resp-is r 500 (internal.text-type "text/plain") (string->bytes "cannot encode JSON"))))

(spec json : (forall (e) (-> Int Json (! [exn] (ServerResponse e))))
  ; j printed as the body (a generated j may hold NaN or infinity: then a 500).
  (prop printed (fn (c j) (match (json-print j)
    ((Ok t) (internal.resp-is (json c j) c (Cons (Pair "Content-Type" "application/json") (Nil)) (string->bytes t)))
    ((Err _) (internal.json-500 (json c j))))))
  (prop non-finite (fn (c x) (internal.json-500 (json c (JObj (Cons (Pair "a" (JArr (Cons (JInt 1) (Cons (JFloat (if x #nan #-inf)) (Nil))))) (Nil)))))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (internal.resp-is (json 201 (JObj (Cons (Pair "é" (JArr (Cons (JInt 1) (Cons (JNull) (Nil))))) (Nil)))) 201
            (Cons (Pair "Content-Type" "application/json") (Nil)) (string->bytes "{\"é\":[1,null]}"))
    (Cons (internal.json-500 (json 200 (JFloat #inf)))
    (Cons (internal.json-500 (json 200 (JFloat #nan)))
    (Nil))))))))
; (json code j): j printed compactly by json-print as the body, with Content-Type
; application/json (no charset: RFC 8259 §11 defines none, and JSON is UTF-8); a j json-print
; refuses (NaN or an infinity in it) is (text 500 "cannot encode JSON").
(def json : (forall (e) (-> Int Json (! [exn] (ServerResponse e)))) (fn (code j)
  (match (json-print j)
    ((Ok t) (bytes code "application/json" (string->bytes t)))
    ((Err _) (text 500 "cannot encode JSON")))))

; The redirect statuses.
(def internal.redirects (Cons 301 (Cons 302 (Cons 303 (Cons 307 (Cons 308 (Nil)))))))

(spec internal.redirect-status? : (-> Int (! [] Bool))
  (prop examples (fn () (all (fn (x) (match x ((Pair c want) (eq (internal.redirect-status? c) want))))
    (Cons (Pair 301 true) (Cons (Pair 302 true) (Cons (Pair 303 true) (Cons (Pair 307 true) (Cons (Pair 308 true)
    (Cons (Pair 300 false) (Cons (Pair 304 false) (Cons (Pair 305 false) (Cons (Pair 306 false) (Cons (Pair 309 false)
    (Cons (Pair 200 false) (Cons (Pair 0 false) (Cons (Pair -301 false) (Nil)))))))))))))))))
  (prop model (fn (n) (let ((c (internal.below n 400)))
    (eq (internal.redirect-status? c) (if (< c 301) false (if (> c 308) false (not (any (fn (x) (eq x c)) (Cons 304 (Cons 305 (Cons 306 (Nil)))))))))))))
; Whether code is one of the redirect statuses (pure, so it can be redirect's requires row).
(def internal.redirect-status? : (-> Int (! [] Bool)) (fn (code) (any (fn (x) (eq x code)) internal.redirects)))

(spec redirect : (forall (e) (-> Int String (! [exn] (ServerResponse e))))
  (requires redirect-status (fn (code location) (internal.redirect-status? code)))
  (prop located (fn (l) (let ((loc (internal.as-value l)))
    (all (fn (c) (internal.resp-is (redirect c loc) c (Cons (Pair "Location" loc) (Nil)) #x"")) internal.redirects))))
  (prop other-codes (fn (n) (let ((c (internal.below n 1000)))
    (if (any (fn (x) (eq x c)) internal.redirects) true (internal.panicked? (catch-fault (fn () (resp-status (redirect c "/")))))))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (internal.resp-is (redirect 303 "/a?b=c d") 303 (Cons (Pair "Location" "/a?b=c d") (Nil)) #x"")
    (Cons (internal.resp-is (redirect 307 "a\tb") 307 (Cons (Pair "Location" "a\tb") (Nil)) #x"")
    (Cons (eq (catch-fault (fn () (resp-status (redirect 308 "https://x/")))) (Ok 308))
    (Cons (eq (catch-fault (fn () (resp-status (redirect 200 "/")))) (Err (Pair "eval.panic" "redirect: not a redirect status: 200")))
    (Cons (internal.panicked? (catch-fault (fn () (resp-status (redirect 300 "/")))))
    (Cons (internal.panicked? (catch-fault (fn () (resp-status (redirect 304 "/")))))
    (Cons (internal.panicked? (catch-fault (fn () (resp-status (redirect 309 "/")))))
    (Cons (eq (catch-fault (fn () (resp-status (redirect 302 "/a\r\nSet-Cookie: x")))) (Err (Pair "eval.panic" "redirect: the location holds a control byte")))
    (Cons (internal.panicked? (catch-fault (fn () (resp-status (redirect 302 (char->string (int->char 0)))))))
    (Nil))))))))))))))
; (redirect code location): code with a Location header and an empty body. A code other than
; 301, 302, 303, 307 or 308, or a location with a control byte other than tab, panics.
(def redirect : (forall (e) (-> Int String (! [exn] (ServerResponse e)))) (fn (code location)
  (if (any (fn (x) (eq x code)) internal.redirects)
    (if (internal.clean-value? location) (SrvResponse code (Cons (Pair "Location" location) (Nil)) (BodyFull #x""))
      (panic "redirect: the location holds a control byte"))
    (panic (string-append "redirect: not a redirect status: " (from-int code))))))

(spec with-header : (forall (e) (-> String String (ServerResponse e) (! [exn] (ServerResponse e))))
  (prop sets (fn (k v hs c b) (let ((name (internal.as-token k)) (val (internal.as-value v)) (hs0 (internal.sample-headers hs)))
    (let ((r (with-header name val (SrvResponse c hs0 (BodyFull b)))))
      (if (eq (header-get (internal.upper name) (resp-headers r)) (Some val))
        (if (eq (resp-status r) c) (eq (internal.body-bytes r) b) false)
        false)))))
  (prop replaces (fn (k v hs1 hs2) (let ((name (internal.as-token k)) (val (internal.as-value v))
                                        (a (internal.sample-headers hs1)) (z (internal.sample-headers hs2)))
    (let ((others (fn (hs) (filter (fn (p) (match p ((Pair n _) (not (eq (internal.lower n) (internal.lower name)))))) hs))))
      (eq (resp-headers (with-header name val (SrvResponse 200 (append a (Cons (Pair (internal.lower name) "old") z)) (BodyFull #x""))))
          (append (others (append a z)) (Cons (Pair name val) (Nil))))))))
  (prop examples (fn () (let ((r (SrvResponse 200 (Cons (Pair "A" "1") (Cons (Pair "x" "1") (Cons (Pair "B" "2") (Cons (Pair "X" "3") (Nil))))) (BodyFull #x"61")))
                              (bad (fn (k v) (internal.panicked? (catch-fault (fn () (resp-status (with-header k v r))))))))
    (all (fn (x) x)
      (Cons (internal.resp-is (with-header "X" "2" r) 200 (Cons (Pair "A" "1") (Cons (Pair "B" "2") (Cons (Pair "X" "2") (Nil)))) #x"61")
      (Cons (internal.resp-is (with-header "Y" "a\tb" r) 200 (append (resp-headers r) (Cons (Pair "Y" "a\tb") (Nil))) #x"61")
      (Cons (internal.resp-is (with-header "x-y" "" (status 204)) 204 (Cons (Pair "x-y" "") (Nil)) #x"")
      (Cons (eq (catch-fault (fn () (resp-status (with-header "a b" "1" r)))) (Err (Pair "eval.panic" "with-header: the header name is not a token")))
      (Cons (eq (catch-fault (fn () (resp-status (with-header "X-Y" "\r" r)))) (Err (Pair "eval.panic" "with-header: a control byte in the value of X-Y")))
      (Cons (bad "a b" "1") (Cons (bad "" "1") (Cons (bad "a:b" "1") (Cons (bad "é" "1")
      (Cons (bad "X" "x\r\ny") (Cons (bad "X" "\n") (Cons (bad "X" (char->string (int->char 0)))
      (Cons (bad "X" (char->string (int->char 127))) (Cons (bad "X" (char->string (int->char 31)))
      (Nil))))))))))))))))))))
; (with-header k v resp): resp with header k set to v: the headers named k in any case are
; removed, the others keep their order, and (Pair k v) is appended. A k that is not a token, or
; a v with a control byte other than tab, panics.
(def with-header : (forall (e) (-> String String (ServerResponse e) (! [exn] (ServerResponse e)))) (fn (k v resp)
  (if (internal.token? k)
    (if (internal.clean-value? v)
      (match resp ((SrvResponse c hs body) (SrvResponse c (append (internal.without (Cons (internal.lower k) (Nil)) hs) (Cons (Pair k v) (Nil))) body)))
      (panic (string-append "with-header: a control byte in the value of " k)))
    (panic "with-header: the header name is not a token"))))

(spec resp-status : (forall (e) (-> (ServerResponse e) (! [] Int)))
  (prop field (fn (c hs b) (eq (resp-status (SrvResponse c hs (BodyFull b))) c))))
(def resp-status : (forall (e) (-> (ServerResponse e) (! [] Int))) (fn (r) (match r ((SrvResponse c _ _) c))))

(spec resp-headers : (forall (e) (-> (ServerResponse e) (! [] (List (Pair String String)))))
  (prop field (fn (c hs b) (eq (resp-headers (SrvResponse c hs (BodyFull b))) hs))))
(def resp-headers : (forall (e) (-> (ServerResponse e) (! [] (List (Pair String String))))) (fn (r) (match r ((SrvResponse _ hs _) hs))))

; ---------------------------------------------------------------- requests

(spec make-request : (-> String String (List (Pair String String)) Bytes (! [exn] ServerRequest))
  (prop origin (fn (n ps q hs b) (let ((m (internal.method-of n)) (path (internal.as-path ps)) (qq (internal.as-query q)) (hs0 (internal.sample-headers hs)))
    (eq (make-request m (internal.target path qq) hs0 b) (SrvRequest m path qq (internal.query-pairs qq) hs0 b (Pair "127.0.0.1" 0) 1 (Nil))))))
  (prop examples (fn () (let ((req (fn (path q hs) (SrvRequest "GET" path q (internal.query-pairs q) hs #x"" (Pair "127.0.0.1" 0) 1 (Nil))))
                              (bad (fn (m t) (internal.panicked? (catch-fault (fn () (req-method (make-request m t (Nil) #x""))))))))
    (all (fn (x) x)
      (Cons (eq (make-request "GET" "/a?x=1" (Nil) #x"") (req "/a" "x=1" (Nil)))
      (Cons (eq (req-query (make-request "GET" "/a?x=1" (Nil) #x"")) (Cons (Pair "x" "1") (Nil)))
      (Cons (eq (make-request "POST" "/p" (internal.cl "2") #x"6869") (SrvRequest "POST" "/p" "" (Nil) (internal.cl "2") #x"6869" (Pair "127.0.0.1" 0) 1 (Nil)))
      (Cons (eq (req-query (make-request "GET" "/q?a+b=%41&c" (Nil) #x"")) (Cons (Pair "a b" "A") (Cons (Pair "c" "") (Nil))))
      (Cons (eq (make-request "OPTIONS" "*" (Nil) #x"") (SrvRequest "OPTIONS" "*" "" (Nil) (Nil) #x"" (Pair "127.0.0.1" 0) 1 (Nil)))
      (Cons (eq (make-request "GET" "http://x:8/a?b" (Cons (Pair "X" "1") (Cons (Pair "host" "o") (Nil))) #x"")
                (req "/a" "b" (Cons (Pair "X" "1") (Cons (Pair "host" "x:8") (Nil)))))
      (Cons (eq (make-request "GET" "https://x/" (Cons (Pair "X" "1") (Nil)) #x"") (req "/" "" (Cons (Pair "X" "1") (Cons (Pair "Host" "x") (Nil)))))
      (Cons (eq (make-request "GET" "/a" (Cons (Pair "Host" "o") (Nil)) #x"") (req "/a" "" (Cons (Pair "Host" "o") (Nil))))
      (Cons (eq (make-request "GET" "http://x/" (Cons (Pair "Host" "") (Nil)) #x"") (req "/" "" (Cons (Pair "Host" "x") (Nil))))
      (Cons (eq (catch-fault (fn () (req-method (make-request "GET" "x" (Nil) #x"")))) (Err (Pair "eval.panic" "make-request: bad request target: x")))
      (Cons (bad "GET" "") (Cons (bad "GET" "x") (Cons (bad "GET" "*") (Cons (bad "GET" "/a#b")
      (Cons (bad "GET" "ftp://x/") (Cons (bad "CONNECT" "h:443")
      (Nil))))))))))))))))))))))
; (make-request method target headers body): a request as the server would read it, to test a
; handler with. The target is split as parse-request splits it (internal.request-target; one it
; refuses panics); an absolute-form target's authority replaces the values of the Host headers,
; or is appended as "Host" when there are none, as the parser does it (internal.with-authority);
; other headers are kept as given. The peer is
; (Pair "127.0.0.1" 0), the version HTTP/1.1 (minor 1), no params.
(def make-request : (-> String String (List (Pair String String)) Bytes (! [exn] ServerRequest)) (fn (method target headers body)
  (match (internal.request-target method target)
    ((Err _) (panic (string-append "make-request: bad request target: " target)))
    ((Ok (Pair auth (Pair path q)))
      (SrvRequest method path q (internal.query-pairs q)
        (match auth ((None) headers) ((Some a) (internal.with-authority a headers)))
        body (Pair "127.0.0.1" 0) 1 (Nil))))))

(spec req-method : (-> ServerRequest (! [] String))
  (prop field (fn (r) (match r ((SrvRequest x _ _ _ _ _ _ _ _) (eq (req-method r) x))))))
(def req-method : (-> ServerRequest (! [] String)) (fn (req) (match req ((SrvRequest x _ _ _ _ _ _ _ _) x))))

(spec req-path : (-> ServerRequest (! [] String))
  (prop field (fn (r) (match r ((SrvRequest _ x _ _ _ _ _ _ _) (eq (req-path r) x))))))
(def req-path : (-> ServerRequest (! [] String)) (fn (req) (match req ((SrvRequest _ x _ _ _ _ _ _ _) x))))

(spec req-raw-query : (-> ServerRequest (! [] String))
  (prop field (fn (r) (match r ((SrvRequest _ _ x _ _ _ _ _ _) (eq (req-raw-query r) x))))))
(def req-raw-query : (-> ServerRequest (! [] String)) (fn (req) (match req ((SrvRequest _ _ x _ _ _ _ _ _) x))))

(spec req-query : (-> ServerRequest (! [] (List (Pair String String))))
  (prop field (fn (r) (match r ((SrvRequest _ _ _ x _ _ _ _ _) (eq (req-query r) x))))))
(def req-query : (-> ServerRequest (! [] (List (Pair String String)))) (fn (req) (match req ((SrvRequest _ _ _ x _ _ _ _ _) x))))

(spec req-headers : (-> ServerRequest (! [] (List (Pair String String))))
  (prop field (fn (r) (match r ((SrvRequest _ _ _ _ x _ _ _ _) (eq (req-headers r) x))))))
(def req-headers : (-> ServerRequest (! [] (List (Pair String String)))) (fn (req) (match req ((SrvRequest _ _ _ _ x _ _ _ _) x))))

(spec req-body : (-> ServerRequest (! [] Bytes))
  (prop field (fn (r) (match r ((SrvRequest _ _ _ _ _ x _ _ _) (eq (req-body r) x))))))
(def req-body : (-> ServerRequest (! [] Bytes)) (fn (req) (match req ((SrvRequest _ _ _ _ _ x _ _ _) x))))

(spec req-peer : (-> ServerRequest (! [] (Pair String Int)))
  (prop field (fn (r) (match r ((SrvRequest _ _ _ _ _ _ x _ _) (eq (req-peer r) x))))))
(def req-peer : (-> ServerRequest (! [] (Pair String Int))) (fn (req) (match req ((SrvRequest _ _ _ _ _ _ x _ _) x))))

(spec req-version : (-> ServerRequest (! [] Int))
  (prop field (fn (r) (match r ((SrvRequest _ _ _ _ _ _ _ x _) (eq (req-version r) x))))))
(def req-version : (-> ServerRequest (! [] Int)) (fn (req) (match req ((SrvRequest _ _ _ _ _ _ _ x _) x))))

(spec req-params : (-> ServerRequest (! [] (List (Pair String String))))
  (prop field (fn (r) (match r ((SrvRequest _ _ _ _ _ _ _ _ x) (eq (req-params r) x))))))
(def req-params : (-> ServerRequest (! [] (List (Pair String String)))) (fn (req) (match req ((SrvRequest _ _ _ _ _ _ _ _ x) x))))

; Test-only: r with headers hs, query pairs qs and params ps.
(def internal.req-with (fn (hs qs ps r) (match r ((SrvRequest m p q _ _ b peer v _) (SrvRequest m p q qs hs b peer v ps)))))

(spec req-header : (-> String ServerRequest (! [exn] (Option String)))
  (prop first (fn (k v hs r) (let ((name (internal.as-token k)))
    (eq (req-header (internal.upper name) (internal.req-with (Cons (Pair (internal.lower name) v) hs) (Nil) (Nil) r)) (Some v)))))
  (prop as-header-get (fn (n r) (eq (req-header n r) (header-get n (req-headers r)))))
  (prop examples (fn () (let ((r (make-request "GET" "/" (Cons (Pair "Content-Type" "a") (Cons (Pair "X" "1") (Cons (Pair "content-type" "b") (Nil)))) #x"")))
    (all (fn (p) (match p ((Pair n want) (eq (req-header n r) want))))
      (Cons (Pair "content-type" (Some "a")) (Cons (Pair "CONTENT-TYPE" (Some "a")) (Cons (Pair "x" (Some "1"))
      (Cons (Pair "Y" (None)) (Cons (Pair "" (None)) (Nil)))))))))))
; (req-header name req): the value of req's first header named name, in any case
; (header-get).
(def req-header : (-> String ServerRequest (! [exn] (Option String))) (fn (name req) (header-get name (req-headers req))))

; The value of the first pair in ps named exactly k (case matters), or None.
(def internal.first-named (fn (k ps) (option-map (fn (p) (match p ((Pair _ v) v))) (find (fn (p) (match p ((Pair n _) (eq n k)))) ps))))

(spec req-param : (-> String ServerRequest (! [] (Option String)))
  (prop first (fn (k v ps r) (eq (req-param k (internal.req-with (Nil) (Nil) (Cons (Pair k v) ps) r)) (Some v))))
  (prop examples (fn () (let ((r (internal.req-with (Cons (Pair "id" "h") (Nil)) (Cons (Pair "id" "q") (Nil)) (Cons (Pair "id" "1") (Cons (Pair "x" "2") (Cons (Pair "id" "3") (Nil))))
                                                   (make-request "GET" "/" (Nil) #x""))))
    (all (fn (p) (match p ((Pair n want) (eq (req-param n r) want))))
      (Cons (Pair "id" (Some "1")) (Cons (Pair "x" (Some "2")) (Cons (Pair "ID" (None)) (Cons (Pair "y" (None)) (Cons (Pair "" (None)) (Nil)))))))))))
; (req-param name req): the first route parameter named exactly name.
(def req-param : (-> String ServerRequest (! [] (Option String))) (fn (name req) (internal.first-named name (req-params req))))

(spec req-query-get : (-> String ServerRequest (! [] (Option String)))
  (prop first (fn (k v qs r) (eq (req-query-get k (internal.req-with (Nil) (Cons (Pair k v) qs) (Nil) r)) (Some v))))
  (prop examples (fn () (let ((r (make-request "GET" "/s?id=1&x=%41&id=3&e&ID=4" (Cons (Pair "id" "h") (Nil)) #x"")))
    (all (fn (p) (match p ((Pair n want) (eq (req-query-get n r) want))))
      (Cons (Pair "id" (Some "1")) (Cons (Pair "x" (Some "A")) (Cons (Pair "e" (Some "")) (Cons (Pair "ID" (Some "4"))
      (Cons (Pair "Id" (None)) (Cons (Pair "y" (None)) (Nil))))))))))))
; (req-query-get name req): the value of the first query pair named exactly name (decoded).
(def req-query-get : (-> String ServerRequest (! [] (Option String))) (fn (name req) (internal.first-named name (req-query req))))

; Test-only: a POST of body b.
(def internal.post-of (fn (b) (make-request "POST" "/" (Nil) b)))

(spec json-body : (-> ServerRequest (! [exn] (Result Json JsonError)))
  ; a printed j reads back as j.
  (prop round-trips (fn (j) (match (json-print j)
    ((Ok t) (eq (json-body (internal.post-of (string->bytes t))) (Ok j)))
    ((Err _) (internal.json-500 (json 200 j))))))
  (prop examples (fn () (all (fn (x) (match x ((Pair b r) (eq (json-body (internal.post-of b)) r))))
    (Cons (Pair #x"ff" (Err (JsonError 0 "body is not UTF-8")))
    (Cons (Pair (string->bytes "x") (Err (JsonError 0 "unexpected character")))
    (Cons (Pair (string->bytes " [1, \"é\"] ") (Ok (JArr (Cons (JInt 1) (Cons (JStr "é") (Nil))))))
    (Cons (Pair #x"" (json-parse ""))
    (Cons (Pair (string->bytes "{\"a\":") (json-parse "{\"a\":"))
    (Cons (Pair #x"5b31ff5d" (Err (JsonError 0 "body is not UTF-8")))
    (Nil)))))))))))
; (json-body req): req's body read as UTF-8 and parsed with json-parse; a body that is not
; UTF-8 is (Err (JsonError 0 "body is not UTF-8")).
(def json-body : (-> ServerRequest (! [exn] (Result Json JsonError))) (fn (req)
  (match (bytes->string (req-body req))
    ((Some s) (json-parse s))
    ((None) (Err (JsonError 0 "body is not UTF-8"))))))

; ---------------------------------------------------------------- the router

; A pattern segment: a literal, a :name parameter, or a *name rest parameter (last only).
(data internal.Seg (internal.Lit String) (internal.Param String) (internal.Rest String))

; A route: its method ("*" for any), its pattern's segments and its handler (plan A28's row).
(data (Route e) (HttpRoute String (List internal.Seg) (-> ServerRequest (! [div exn | e] (ServerResponse e)))))

; Routes in declaration order (plan A6: mount flattens).
(data (Router e) (HttpRouter (List (Route e))))

; What internal.select found: the chosen route's index (in declaration order) and its params;
; the methods a 405's Allow lists; or no route.
(data internal.Choice (internal.Chose Int (List (Pair String String))) (internal.Wrong (List String)) (internal.NoRoute))

; Test-only: a generated string as one path segment of a-z (never empty, never a pattern sigil).
(def internal.word (fn (s) (let ((t (from-chars (filter (fn (c) (if (>= (char->int c) 97) (<= (char->int c) 122) false)) (chars s)))))
  (if (eq t "") "w" t))))
; Test-only: a handler answering with status n.
(def internal.tag (fn (n) (fn (req) (status n))))
; Test-only: internal.select, as the laws call it.
(def internal.pick (fn (method path r) (internal.select method path r)))
; Test-only: a router of a and b, a first when first.
(def internal.two (fn (first a b) (routes (if first (Cons a (Cons b (Nil))) (Cons b (Cons a (Nil)))))))
; Test-only: a's index in internal.two.
(def internal.at (fn (first i) (if first i (- 1 i))))
; Test-only: whether a catch-fault result is the panic with message m.
(def internal.panic-is (fn (m r) (eq r (Err (Pair "eval.panic" m)))))

(spec internal.segments : (-> String (! [exn] (List String)))
  (prop words (fn (ws) (let ((xs (map internal.word ws)))
    (eq (internal.segments (join "" (map (fn (w) (string-append "/" w)) xs))) xs))))
  (prop examples (fn () (all (fn (x) (match x ((Pair s r) (eq (internal.segments s) r))))
    (Cons (Pair "/" (Nil)) (Cons (Pair "" (Nil)) (Cons (Pair "/a" (Cons "a" (Nil))) (Cons (Pair "/a/b" (Cons "a" (Cons "b" (Nil))))
    (Cons (Pair "/a/" (Cons "a" (Cons "" (Nil)))) (Cons (Pair "//" (Cons "" (Cons "" (Nil))))
    (Cons (Pair "/a%2Fb/:c" (Cons "a%2Fb" (Cons ":c" (Nil)))) (Cons (Pair "*" (Cons "*" (Nil))) (Cons (Pair "a/b" (Cons "a" (Cons "b" (Nil))))
    (Nil))))))))))))))
; A path's or pattern's segments: s without its leading /, split on / ("/" and "" have none; a
; trailing / gives a last "" segment). Nothing is decoded here.
(def internal.segments : (-> String (! [exn] (List String))) (fn (s)
  (let ((t (if (starts-with "/" s) (substring 1 (string-length s) s) s)))
    (if (eq t "") (Nil) (split "/" t)))))

(spec internal.seg-problem : (-> (List internal.Seg) (! [exn] (Option String)))
  (prop examples (fn () (all (fn (x) (match x ((Pair segs r) (eq (internal.seg-problem segs) r))))
    (Cons (Pair (Nil) (None))
    (Cons (Pair (Cons (internal.Lit "") (Cons (internal.Param "a") (Cons (internal.Rest "b") (Nil)))) (None))
    (Cons (Pair (Cons (internal.Param "") (Nil)) (Some "a parameter has no name"))
    (Cons (Pair (Cons (internal.Lit "a") (Cons (internal.Rest "") (Nil))) (Some "a parameter has no name"))
    (Cons (Pair (Cons (internal.Rest "r") (Cons (internal.Lit "x") (Nil))) (Some "*r is not the last segment"))
    (Cons (Pair (Cons (internal.Param "") (Cons (internal.Rest "r") (Cons (internal.Lit "x") (Nil)))) (Some "a parameter has no name"))
    (Cons (Pair (Cons (internal.Lit "x") (Cons (internal.Rest "r") (Cons (internal.Rest "s") (Nil)))) (Some "*r is not the last segment"))
    (Cons (Pair (Cons (internal.Rest "a") (Cons (internal.Param "a") (Nil))) (Some "*a is not the last segment"))
    (Cons (Pair (Cons (internal.Param "a") (Cons (internal.Param "a") (Nil))) (Some "two parameters are named a"))
    (Cons (Pair (Cons (internal.Param "b") (Cons (internal.Param "a") (Cons (internal.Rest "a") (Nil)))) (Some "two parameters are named a"))
    (Cons (Pair (Cons (internal.Param "a") (Cons (internal.Lit "a") (Nil))) (None))
    (Cons (Pair (Cons (internal.Lit "a") (Cons (internal.Lit "a") (Nil))) (None))
    (Nil)))))))))))))))))
; Why segs are not a pattern, or None: a parameter with an empty name, a rest parameter before
; the last segment, or two parameters with one name (checked in that order).
(def internal.seg-problem : (-> (List internal.Seg) (! [exn] (Option String))) (fn (segs)
  (let ((names (concat-map (fn (s) (match s ((internal.Lit _) (Nil)) ((internal.Param n) (Cons n (Nil))) ((internal.Rest n) (Cons n (Nil))))) segs)))
    (if (any (fn (n) (eq n "")) names) (Some "a parameter has no name")
      (match (find (fn (s) (match s ((internal.Rest _) true) (_ false))) (take (- (length segs) 1) segs))
        ((Some (internal.Rest n)) (Some (string-append "*" (string-append n " is not the last segment"))))
        (_ (option-map (fn (n) (string-append "two parameters are named " n))
                       (find (fn (n) (> (length (filter (fn (m) (eq m n)) names)) 1)) names))))))))

(spec internal.pattern : (-> String (! [exn] (List internal.Seg)))
  (prop literals (fn (ws) (let ((xs (map internal.word ws)))
    (eq (internal.pattern (string-append "/" (join "/" xs))) (map (fn (x) (internal.Lit x)) xs)))))
  (prop examples (fn () (let ((bad (fn (p why) (internal.panic-is (string-append "bad route pattern `" (string-append p (string-append "`: " why)))
                                                                  (catch-fault (fn () (length (internal.pattern p))))))))
    (all (fn (x) x)
      (Cons (eq (internal.pattern "/") (Nil))
      (Cons (eq (internal.pattern "/a/:b/*c") (Cons (internal.Lit "a") (Cons (internal.Param "b") (Cons (internal.Rest "c") (Nil)))))
      (Cons (eq (internal.pattern "/a/") (Cons (internal.Lit "a") (Cons (internal.Lit "") (Nil))))
      (Cons (eq (internal.pattern "/*r") (Cons (internal.Rest "r") (Nil)))
      (Cons (eq (internal.pattern "/a%20b/x:y/:é") (Cons (internal.Lit "a b") (Cons (internal.Lit "x:y") (Cons (internal.Param "é") (Nil)))))
      (Cons (eq (internal.pattern "/caf%C3%A9/a+b%zz/%3Ax") (Cons (internal.Lit "café") (Cons (internal.Lit "a+b%zz") (Cons (internal.Lit ":x") (Nil)))))
      (Cons (bad "a" "it does not start with /") (Cons (bad "" "it does not start with /")
      (Cons (bad "/:" "a parameter has no name") (Cons (bad "/a/*" "a parameter has no name")
      (Cons (bad "/*r/x" "*r is not the last segment") (Cons (bad "/:a/:a" "two parameters are named a")
      (Cons (bad "/:a/*a" "two parameters are named a")
      (Nil)))))))))))))))))))
; A route pattern's segments (plan A9): it starts with /; a segment :name is a parameter, *name
; a rest parameter (the last segment only), anything else a literal, percent-decoded once here
; as path segments are (internal.path-segs), so "/caf%C3%A9" matches a request for that path. A
; bad pattern panics with "bad route pattern `P`: why" (internal.seg-problem's why).
(def internal.pattern : (-> String (! [exn] (List internal.Seg))) (fn (p)
  (let ((segs (map (fn (s) (if (starts-with ":" s) (internal.Param (substring 1 (string-length s) s))
                             (if (starts-with "*" s) (internal.Rest (substring 1 (string-length s) s)) (internal.Lit (internal.percent-decode false s)))))
                   (internal.segments p))))
    (match (if (starts-with "/" p) (internal.seg-problem segs) (Some "it does not start with /"))
      ((Some why) (panic (string-append "bad route pattern `" (string-append p (string-append "`: " why)))))
      ((None) segs)))))

(spec internal.path-segs : (-> String (! [exn] (List String)))
  (prop words (fn (ws) (let ((xs (map internal.word ws)))
    (eq (internal.path-segs (string-append "/" (join "/" xs))) xs))))
  (prop examples (fn () (all (fn (x) (match x ((Pair s r) (eq (internal.path-segs s) r))))
    (Cons (Pair "/" (Nil)) (Cons (Pair "/a/b/" (Cons "a" (Cons "b" (Cons "" (Nil)))))
    (Cons (Pair "/a%20b/%C3%A9" (Cons "a b" (Cons "é" (Nil)))) (Cons (Pair "/a%2Fb" (Cons "a/b" (Nil))) (Cons (Pair "/a+b/%zz" (Cons "a+b" (Cons "%zz" (Nil))))
    (Cons (Pair "/%2e%2E" (Cons ".." (Nil)))
    (Nil)))))))))))
; A request path's segments, as internal.segments cuts them, each percent-decoded (plan A9: %XX
; in either case, an invalid escape kept, + kept; internal.percent-decode).
(def internal.path-segs : (-> String (! [exn] (List String))) (fn (path) (map (fn (s) (internal.percent-decode false s)) (internal.segments path))))

(spec internal.route-key : (-> (List internal.Seg) (List String) (! [exn] (Option (Pair (List Int) (List (Pair String String))))))
  (prop lengths (fn (ps ss) (let ((segs (map (fn (p) (match p ((Pair k w) (let ((x (internal.word w))) (if (eq (internal.below k 3) 0) (internal.Lit x) (internal.Param x)))))) ps))
                                  (path (map internal.word ss)))
    (all (fn (pat) (match (internal.route-key pat path) ((Some (Pair k _)) (eq (length k) (+ (length path) 1))) ((None) true)))
         (Cons segs (Cons (append segs (Cons (internal.Rest "r") (Nil))) (Cons (map (fn (s) (internal.Param s)) path) (Cons (map (fn (x) (internal.Lit x)) path) (Nil)))))))))
  (prop examples (fn () (all (fn (x) (match x ((Pair (Pair p s) r) (eq (internal.route-key (internal.pattern p) (internal.segments s)) r))))
    (Cons (Pair (Pair "/" "/") (Some (Pair (Cons 1 (Nil)) (Nil))))
    (Cons (Pair (Pair "/" "/a") (None)) (Cons (Pair (Pair "/a" "/") (None)) (Cons (Pair (Pair "/:a" "/") (None))
    (Cons (Pair (Pair "/a/b" "/a/b") (Some (Pair (Cons 3 (Cons 3 (Cons 1 (Nil)))) (Nil))))
    (Cons (Pair (Pair "/a/b" "/a/c") (None)) (Cons (Pair (Pair "/a/b" "/a") (None)) (Cons (Pair (Pair "/a" "/a/b") (None))
    (Cons (Pair (Pair "/a/:x/:y" "/a/b/c") (Some (Pair (Cons 3 (Cons 2 (Cons 2 (Cons 1 (Nil))))) (Cons (Pair "x" "b") (Cons (Pair "y" "c") (Nil))))))
    (Cons (Pair (Pair "/a/*r" "/a") (Some (Pair (Cons 3 (Cons 0 (Nil))) (Cons (Pair "r" "") (Nil)))))
    (Cons (Pair (Pair "/a/*r" "/a/b/c") (Some (Pair (Cons 3 (Cons 1 (Cons 1 (Cons 0 (Nil))))) (Cons (Pair "r" "b/c") (Nil)))))
    (Cons (Pair (Pair "/:p/*r" "/x/") (Some (Pair (Cons 2 (Cons 1 (Cons 0 (Nil)))) (Cons (Pair "p" "x") (Cons (Pair "r" "") (Nil))))))
    (Cons (Pair (Pair "/*r" "/") (Some (Pair (Cons 0 (Nil)) (Cons (Pair "r" "") (Nil)))))
    (Cons (Pair (Pair "/a/" "/a/") (Some (Pair (Cons 3 (Cons 3 (Cons 1 (Nil)))) (Nil))))
    (Cons (Pair (Pair "/a/" "/a") (None)) (Cons (Pair (Pair "/:x" "/a/") (None))
    (Nil)))))))))))))))))))))
; How route pattern pat matches path segments segs (plan A7, investigation d), or None: one rank
; per path segment (a literal 3, a parameter 2, a segment *rest takes 1), then 1 when the pattern
; ended with the path or 0 when *rest took the rest, so every key has (length segs) + 1 entries
; and compare orders keys lexicographically; and the captured params, in pattern order (*rest's
; value is the segments it took joined by /, "" for none).
(def internal.route-key : (-> (List internal.Seg) (List String) (! [exn] (Option (Pair (List Int) (List (Pair String String)))))) (fn (pat segs)
  (match pat
    ((Nil) (match segs ((Nil) (Some (Pair (Cons 1 (Nil)) (Nil)))) ((Cons _ _) (None))))
    ((Cons p ps) (match p
      ((internal.Rest n) (Some (Pair (append (map (fn (s) 1) segs) (Cons 0 (Nil))) (Cons (Pair n (join "/" segs)) (Nil)))))
      (_ (match segs
        ((Nil) (None))
        ((Cons s ss) (match (match p ((internal.Lit l) (if (eq l s) (Some (Pair 3 (Nil))) (None))) ((internal.Param n) (Some (Pair 2 (Cons (Pair n s) (Nil))))) ((internal.Rest _) (None)))
          ((None) (None))
          ((Some (Pair r got)) (option-map (fn (k) (match k ((Pair ks vs) (Pair (Cons r ks) (append got vs))))) (internal.route-key ps ss))))))))))))

(spec internal.allow : (-> (List String) (! [exn] (List String)))
  (prop sorted (fn (ms) (let ((a (internal.allow ms))) (eq a (dedup (sort a))))))
  (prop examples (fn () (all (fn (x) (match x ((Pair ms r) (eq (internal.allow ms) r))))
    (Cons (Pair (Nil) (Nil)) (Cons (Pair (Cons "POST" (Nil)) (Cons "POST" (Nil)))
    (Cons (Pair (Cons "POST" (Cons "GET" (Cons "POST" (Nil)))) (Cons "GET" (Cons "HEAD" (Cons "POST" (Nil)))))
    (Cons (Pair (Cons "GET" (Cons "HEAD" (Nil))) (Cons "GET" (Cons "HEAD" (Nil))))
    (Cons (Pair (Cons "HEAD" (Nil)) (Cons "HEAD" (Nil))) (Cons (Pair (Cons "get" (Nil)) (Cons "get" (Nil)))
    (Cons (Pair (Cons "PUT" (Cons "DELETE" (Cons "PUT" (Nil)))) (Cons "DELETE" (Cons "PUT" (Nil))))
    (Nil))))))))))))
; A 405's Allow methods (plan A8): ms sorted and deduplicated, with HEAD added when GET is there.
(def internal.allow : (-> (List String) (! [exn] (List String))) (fn (ms)
  (dedup (sort (if (any (fn (m) (eq m "GET")) ms) (Cons "HEAD" ms) ms)))))

; The hits internal.select ranks: (Pair method (Pair index (Pair key params))).
(spec internal.best : (-> String (List (Pair String (Pair Int (Pair (List Int) (List (Pair String String)))))) (! [exn] (Option internal.Choice)))
  (prop examples (fn () (let ((hit (fn (m i k) (Pair m (Pair i (Pair k (Cons (Pair "i" (from-int i)) (Nil))))))) (chose (fn (i) (Some (internal.Chose i (Cons (Pair "i" (from-int i)) (Nil)))))))
    (all (fn (x) (match x ((Pair (Pair m hs) r) (eq (internal.best m hs) r))))
      (Cons (Pair (Pair "GET" (Nil)) (None))
      (Cons (Pair (Pair "GET" (Cons (hit "POST" 0 (Cons 3 (Nil))) (Nil))) (None))
      (Cons (Pair (Pair "GET" (Cons (hit "POST" 0 (Cons 3 (Nil))) (Cons (hit "GET" 1 (Cons 2 (Nil))) (Nil)))) (chose 1))
      (Cons (Pair (Pair "GET" (Cons (hit "GET" 0 (Cons 2 (Nil))) (Cons (hit "GET" 1 (Cons 3 (Nil))) (Nil)))) (chose 1))
      (Cons (Pair (Pair "GET" (Cons (hit "GET" 0 (Cons 3 (Nil))) (Cons (hit "GET" 1 (Cons 2 (Nil))) (Nil)))) (chose 0))
      (Cons (Pair (Pair "GET" (Cons (hit "GET" 0 (Cons 2 (Nil))) (Cons (hit "*" 1 (Cons 2 (Nil))) (Nil)))) (chose 0))
      (Cons (Pair (Pair "GET" (Cons (hit "*" 0 (Cons 2 (Cons 1 (Nil)))) (Cons (hit "GET" 1 (Cons 2 (Cons 3 (Nil)))) (Cons (hit "GET" 2 (Cons 2 (Cons 3 (Nil)))) (Nil))))) (chose 1))
      (Cons (Pair (Pair "get" (Cons (hit "GET" 0 (Cons 2 (Nil))) (Nil))) (None))
      (Cons (Pair (Pair "GET" (Cons (hit "*" 0 (Cons 2 (Nil))) (Nil))) (chose 0))
      (Cons (Pair (Pair "*" (Cons (hit "GET" 0 (Cons 3 (Nil))) (Cons (hit "*" 1 (Cons 2 (Nil))) (Nil)))) (chose 1))
      (Cons (Pair (Pair "*" (Cons (hit "GET" 0 (Cons 3 (Nil))) (Nil))) (None))
      (Nil)))))))))))))))))
; Among hits whose method is m or "*", the one with the highest key, the first of those on a
; tie (compare on (List Int) is lexicographic), as the Choice for it; None when none.
(def internal.best : (-> String (List (Pair String (Pair Int (Pair (List Int) (List (Pair String String)))))) (! [exn] (Option internal.Choice))) (fn (m hits)
  (option-map (fn (h) (match h ((Pair _ (Pair i (Pair _ ps))) (internal.Chose i ps))))
    (fold (fn (acc h) (match h ((Pair hm (Pair _ (Pair k _)))
            (if (if (eq hm m) true (eq hm "*"))
              (match acc ((None) (Some h)) ((Some (Pair _ (Pair _ (Pair bk _)))) (if (> (compare k bk) 0) (Some h) acc)))
              acc))))
          (None) hits))))

; (internal.select method path r) (plan A7, A8): among r's routes that match path (a path not
; starting with / matches none), the best (internal.best) whose method is method or "*"; for
; HEAD, else the best GET route; else, when some route matches path, Wrong with internal.allow
; of their methods; else NoRoute. The laws below are its properties.
(def internal.select : (forall (e) (-> String String (Router e) (! [exn] internal.Choice))) (fn (method path r)
  (match r ((HttpRouter rs)
    (let ((segs (internal.path-segs path)))
      (let ((hits (if (starts-with "/" path)
                    (concat-map (fn (x) (match x ((Pair i (HttpRoute m pat _)) (match (internal.route-key pat segs) ((Some kp) (Cons (Pair m (Pair i kp)) (Nil))) ((None) (Nil))))))
                                (enumerate rs))
                    (Nil))))
        (match (internal.best method hits)
          ((Some c) c)
          ((None) (match (if (eq method "HEAD") (internal.best "GET" hits) (None))
            ((Some c) c)
            ((None) (match hits
              ((Nil) (internal.NoRoute))
              ((Cons _ _) (internal.Wrong (internal.allow (map (fn (h) (match h ((Pair m _) m))) hits)))))))))))))))

; Test-only: whether route rt, alone in a router, is chosen for method m on /p/v (and its
; handler answers 299), and a method no route has gets 405 with Allow as for (Cons m (Nil)), or
; is chosen too when any.
(def internal.route-as (fn (rt m any) (let ((r (routes (Cons rt (Nil)))) (got (internal.Chose 0 (Cons (Pair "x" "v") (Nil)))))
  (all (fn (x) x)
    (Cons (eq (internal.select m "/p/v" r) got)
    (Cons (eq (resp-status ((router-handler r) (make-request m "/p/v" (Nil) #x""))) 299)
    (Cons (eq (internal.select "NOPE" "/p/v" r) (if any got (internal.Wrong (internal.allow (Cons m (Nil))))))
    (Cons (eq (internal.select m "/q/v" r) (internal.NoRoute))
    (Nil)))))))))

(spec route : (forall (e) (-> String String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop methods (fn (m) (let ((meth (internal.method-of m))) (internal.route-as (route meth "/p/:x" (internal.tag 299)) meth false))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (internal.route-as (route "*" "/p/:x" (internal.tag 299)) "GET" true)
    (Cons (internal.route-as (route "M-SEARCH" "/p/:x" (internal.tag 299)) "M-SEARCH" false)
    (Cons (internal.panic-is "bad route pattern `p`: it does not start with /" (catch-fault (fn () (length (match (routes (Cons (route "GET" "p" (internal.tag 1)) (Nil))) ((HttpRouter rs) rs))))))
    (Nil))))))))
; (route method pattern h): a route for method ("*": any) and pattern (plan A9) to handler h.
(def route : (forall (e) (-> String String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (method pattern h)
  (HttpRoute method (internal.pattern pattern) h)))

(spec route-get : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop examples (fn () (internal.route-as (route-get "/p/:x" (internal.tag 299)) "GET" false))))
(def route-get : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (pattern h) (route "GET" pattern h)))
(spec route-post : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop examples (fn () (internal.route-as (route-post "/p/:x" (internal.tag 299)) "POST" false))))
(def route-post : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (pattern h) (route "POST" pattern h)))
(spec route-put : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop examples (fn () (internal.route-as (route-put "/p/:x" (internal.tag 299)) "PUT" false))))
(def route-put : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (pattern h) (route "PUT" pattern h)))
(spec route-patch : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop examples (fn () (internal.route-as (route-patch "/p/:x" (internal.tag 299)) "PATCH" false))))
(def route-patch : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (pattern h) (route "PATCH" pattern h)))
(spec route-delete : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop examples (fn () (internal.route-as (route-delete "/p/:x" (internal.tag 299)) "DELETE" false))))
(def route-delete : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (pattern h) (route "DELETE" pattern h)))
(spec route-head : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop examples (fn () (internal.route-as (route-head "/p/:x" (internal.tag 299)) "HEAD" false))))
(def route-head : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (pattern h) (route "HEAD" pattern h)))
(spec route-options : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop examples (fn () (internal.route-as (route-options "/p/:x" (internal.tag 299)) "OPTIONS" false))))
(def route-options : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (pattern h) (route "OPTIONS" pattern h)))
(spec route-any : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e))))
  (prop examples (fn () (all (fn (m) (internal.route-as (route-any "/p/:x" (internal.tag 299)) m true)) (Cons "GET" (Cons "BREW" (Nil)))))))
(def route-any : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [exn] (Route e)))) (fn (pattern h) (route "*" pattern h)))

(spec routes : (forall (e) (-> (List (Route e)) (! [] (Router e))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.select "GET" "/" (routes (Nil))) (internal.NoRoute))
    (Cons (eq (internal.select "GET" "/b" (routes (Cons (route-get "/a" (internal.tag 1)) (Cons (route-get "/b" (internal.tag 2)) (Cons (route-get "/b" (internal.tag 3)) (Nil))))))
              (internal.Chose 1 (Nil)))
    (Cons (eq (internal.select "GET" "/caf%c3%a9" (routes (Cons (route-get "/caf%C3%A9" (internal.tag 1)) (Nil)))) (internal.Chose 0 (Nil)))
    (Cons (eq (internal.select "GET" "/café" (routes (Cons (route-get "/caf%C3%A9" (internal.tag 1)) (Nil)))) (internal.Chose 0 (Nil)))
    (Nil)))))))))
; (routes rs): a router of rs, in declaration order (ties go to the earlier route).
(def routes : (forall (e) (-> (List (Route e)) (! [] (Router e)))) (fn (rs) (HttpRouter rs)))

(spec mount : (forall (e) (-> String (Router e) (Router e) (! [exn] (Router e))))
  (prop examples (fn () (let ((sub (routes (Cons (route-get "/" (internal.tag 1)) (Cons (route-post "/p/:pid" (internal.tag 2)) (Nil)))))
                              (top (routes (Cons (route-get "/x" (internal.tag 3)) (Nil))))
                              (bad (fn (p s why) (internal.panic-is (string-append "bad mount prefix `" (string-append p (string-append "`: " why)))
                                                                    (catch-fault (fn () (internal.select "GET" "/" (mount p s top))))))))
    (let ((r (mount "/u/:id" sub top)))
      (all (fn (x) x)
        (Cons (eq (internal.select "GET" "/x" r) (internal.Chose 0 (Nil)))
        (Cons (eq (internal.select "GET" "/u/7" r) (internal.Chose 1 (Cons (Pair "id" "7") (Nil))))
        (Cons (eq (internal.select "POST" "/u/7/p/8" r) (internal.Chose 2 (Cons (Pair "id" "7") (Cons (Pair "pid" "8") (Nil)))))
        (Cons (eq (internal.select "GET" "/u/7/p/8" r) (internal.Wrong (Cons "POST" (Nil))))
        (Cons (eq (internal.select "GET" "/p/8" r) (internal.NoRoute))
        (Cons (eq (internal.select "GET" "/x" (mount "/" sub top)) (internal.Chose 0 (Nil)))
        (Cons (eq (internal.select "GET" "/" (mount "/" sub top)) (internal.Chose 1 (Nil)))
        (Cons (eq (internal.select "GET" "/a/b" (mount "/a" (mount "/b" sub (routes (Nil))) top)) (internal.Chose 1 (Nil)))
        (Cons (eq (resp-status ((router-handler (mount "/u/:id" sub top)) (make-request "POST" "/u/7/p/8" (Nil) #x""))) 2)
        (Cons (bad "/a/*r" sub "it has a *rest segment")
        (Cons (bad "/a/" sub "it ends with /") (Cons (bad "/u/:id/" sub "it ends with /")
        (Cons (bad "/:pid" sub "two parameters are named pid")
        (Cons (internal.panic-is "bad route pattern `a`: it does not start with /" (catch-fault (fn () (internal.select "GET" "/" (mount "a" sub top)))))
        (Cons (eq (internal.select "GET" "/:pid" (mount "/:pid" (routes (Nil)) top)) (internal.NoRoute))
        (Nil))))))))))))))))))))))
; (mount prefix sub parent): parent's routes, then sub's, each with prefix's segments in front
; (plan A6). A bad prefix panics as a pattern does; so do a *rest in it, a trailing / (but "/"),
; and a parameter name it shares with one of sub's routes ("bad mount prefix `P`: why").
(def mount : (forall (e) (-> String (Router e) (Router e) (! [exn] (Router e)))) (fn (prefix sub parent)
  (let ((pre (internal.pattern prefix))
        (bad (fn (why) (panic (string-append "bad mount prefix `" (string-append prefix (string-append "`: " why)))))))
    (if (any (fn (s) (match s ((internal.Rest _) true) (_ false))) pre) (bad "it has a *rest segment")
      (if (if (ends-with "/" prefix) (not (eq prefix "/")) false) (bad "it ends with /")
      (match sub ((HttpRouter rs) (match parent ((HttpRouter ps)
        (HttpRouter (append ps (map (fn (rt) (match rt ((HttpRoute m segs h)
                                  (let ((all-segs (append pre segs)))
                                    (match (internal.seg-problem all-segs) ((Some why) (bad why)) ((None) (HttpRoute m all-segs h)))))))
                                rs))))))))))))

; Test-only: middleware adding header X-W: v.
(def internal.add-x (fn (v) (fn (h) (fn (req) (with-header "X-W" v (h req))))))

(spec router-wrap : (forall (e) (-> (-> (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e))))) (Router e) (! [] (Router e))))
  (prop examples (fn () (let ((r (router-wrap (internal.add-x "1") (routes (Cons (route-get "/a" (internal.tag 201)) (Cons (route-get "/b" (internal.tag 202)) (Nil))))))
                              (call (fn (r m p) ((router-handler r) (make-request m p (Nil) #x"")))))
    (all (fn (x) x)
      (Cons (eq (resp-headers (call r "GET" "/a")) (Cons (Pair "X-W" "1") (Nil)))
      (Cons (eq (resp-status (call r "GET" "/b")) 202)
      (Cons (eq (resp-headers (call r "GET" "/b")) (Cons (Pair "X-W" "1") (Nil)))
      (Cons (eq (resp-headers (call (router-wrap (internal.add-x "2") r) "GET" "/a")) (Cons (Pair "X-W" "2") (Nil)))
      (Cons (eq (resp-status (call r "GET" "/c")) 404)
      (Cons (eq (header-get "X-W" (resp-headers (call r "GET" "/c"))) (None))
      (Cons (eq (internal.select "GET" "/b" r) (internal.Chose 1 (Nil)))
      (Nil)))))))))))))
; (router-wrap mw r): r with each route's handler h replaced by (mw h). The router's own 404 and
; 405 answers are not routes, so mw does not see them (wrap the router-handler for that).
(def router-wrap : (forall (e) (-> (-> (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e))))) (Router e) (! [] (Router e)))) (fn (mw r)
  (match r ((HttpRouter rs) (HttpRouter (map (fn (rt) (match rt ((HttpRoute m segs h) (HttpRoute m segs (mw h))))) rs))))))

; Test-only: an unannotated handler written without exn (plan T0-3): it fits route-get and
; router-handler as is.
(def internal.echo-id (fn (req) (text 200 (unwrap-or "" (req-param "id" req)))))

(spec router-handler : (forall (e) (-> (Router e) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e))))))
  (prop params (fn (w) (let ((id (internal.word w)))
    (eq (internal.body-bytes ((router-handler (routes (Cons (route-get "/u/:id" internal.echo-id) (Nil)))) (make-request "GET" (string-append "/u/" id) (Nil) #x"")))
        (string->bytes id)))))
  (prop examples (fn () (let ((r (routes (Cons (route-get "/u/:id" internal.echo-id) (Cons (route-post "/u/:id" (internal.tag 201)) (Cons (route-put "/v" (internal.tag 202)) (Nil))))))
                              (call (fn (m p) ((router-handler r) (make-request m p (Nil) #x""))))
                              (seen (fn (req) (let ((kv (fn (ps) (join "&" (map (fn (p) (match p ((Pair k v) (string-append k (string-append "=" v))))) ps)))))
                                (text 200 (join "|" (Cons (req-method req) (Cons (req-path req) (Cons (req-raw-query req) (Cons (kv (req-query req))
                                                    (Cons (kv (req-headers req)) (Cons (from-int (req-version req)) (Cons (kv (req-params req)) (Nil))))))))))))))
    (all (fn (x) x)
      (Cons (internal.resp-is (call "GET" "/u/a%20b") 200 (internal.text-type "text/plain") (string->bytes "a b"))
      (Cons (eq (resp-status (call "POST" "/u/1")) 201)
      (Cons (internal.resp-is (call "DELETE" "/u/1") 405 (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "Allow" "GET, HEAD, POST") (Nil))) (string->bytes "Method Not Allowed"))
      (Cons (eq (resp-headers (call "GET" "/v")) (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "Allow" "PUT") (Nil))))
      (Cons (internal.resp-is (call "GET" "/w") 404 (internal.text-type "text/plain") (string->bytes "Not Found"))
      (Cons (eq (resp-status (call "OPTIONS" "*")) 404)
      (Cons (internal.resp-is (call "HEAD" "/u/x") 200 (internal.text-type "text/plain") (string->bytes "x"))
      (Cons (eq (internal.body-bytes ((router-handler (routes (Cons (route-any "/s/:a/*r" seen) (Nil)))) (make-request "PATCH" "/s/1/x%2Fy/z?q=1&w" (Cons (Pair "H" "v") (Nil)) #x"")))
                (string->bytes "PATCH|/s/1/x%2Fy/z|q=1&w|q=1&w=|H=v|1|a=1&r=x/y/z"))
      (Cons (eq (internal.body-bytes ((router-handler (routes (Cons (route-get "/u/:id" seen) (Nil))))
                                      (internal.req-with (Nil) (Nil) (Cons (Pair "old" "1") (Nil)) (make-request "GET" "/u/2" (Nil) #x""))))
                (string->bytes "GET|/u/2||||1|id=2"))
      (Nil)))))))))))))))
; (router-handler r): the handler that routes each request through r (plan A7, A8): the route
; internal.select chooses gets the request with its params (replacing any); a path some route
; matches for other methods only is 405 Method Not Allowed with Allow; anything else not-found.
(def router-handler : (forall (e) (-> (Router e) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e)))))) (fn (r) (fn (req)
  (match (internal.select (req-method req) (req-path req) r)
    ((internal.Chose i ps) (match r ((HttpRouter rs) (match (nth i rs)
      ((Some (HttpRoute _ _ h)) (h (match req ((SrvRequest m p q qs hs b peer v _) (SrvRequest m p q qs hs b peer v ps)))))
      ; unreachable: i comes from rs (internal.select numbers them with enumerate)
      ((None) not-found)))))
    ((internal.Wrong ms) (with-header "Allow" (join ", " ms) (text 405 "Method Not Allowed")))
    ((internal.NoRoute) not-found)))))

; ---------------------------------------------------------------- files

(spec internal.safe-rel : (-> String (! [exn] (Option String)))
  (prop words (fn (ws) (let ((p (join "/" (map internal.word (Cons "a" ws))))) (eq (internal.safe-rel p) (Some p)))))
  (prop examples (fn () (all (fn (x) (match x ((Pair s r) (eq (internal.safe-rel s) r))))
    (Cons (Pair "a.txt" (Some "a.txt")) (Cons (Pair "d/e/f.css" (Some "d/e/f.css")) (Cons (Pair "a..b" (Some "a..b"))
    (Cons (Pair "a/b.c/d." (Some "a/b.c/d."))
    (Cons (Pair ".well-known/x" (None)) (Cons (Pair ".env" (None)) (Cons (Pair ".git/config" (None)) (Cons (Pair "a/.hidden/b" (None))
    (Cons (Pair "a/.b" (None)) (Cons (Pair "..." (None))
    (Cons (Pair "" (None)) (Cons (Pair "." (None)) (Cons (Pair ".." (None)) (Cons (Pair "a/../b" (None)) (Cons (Pair "a/./b" (None))
    (Cons (Pair "a//b" (None)) (Cons (Pair "a/" (None)) (Cons (Pair "/a" (None)) (Cons (Pair "a\\b" (None)) (Cons (Pair "b\\a" (None))
    (Cons (Pair (string-append "a" (char->string (int->char 0))) (None))
    (Nil))))))))))))))))))))))))))
; A rest param's value as a path under the served root, or None (plan A22): no \ or NUL in it, and
; every /-separated segment non-empty and not starting with "." (so not . or .., and no dotfile:
; .env, .git/config and a/.hidden/b are refused).
(def internal.safe-rel : (-> String (! [exn] (Option String))) (fn (rel)
  (if (any (fn (c) (any (fn (k) (eq (char->int c) k)) (Cons 92 (Cons 0 (Nil))))) (chars rel)) (None)
    (if (any (fn (s) (if (eq s "") true (starts-with "." s))) (split "/" rel)) (None)
      (Some rel)))))

(spec internal.rel-under : (-> String String (! [exn] (Option String)))
  (prop children (fn (ws) (let ((xs (map internal.word ws)))
    (eq (internal.rel-under "/r" (join "/" (Cons "/r" xs))) (Some (join "/" xs))))))
  (prop siblings (fn (w) (eq (internal.rel-under "/r" (string-append "/r" (internal.word w))) (None))))
  (prop examples (fn () (all (fn (x) (match x ((Pair (Pair r t) s) (eq (internal.rel-under r t) s))))
    (Cons (Pair (Pair "/a" "/a/b") (Some "b")) (Cons (Pair (Pair "/a" "/ab") (None)) (Cons (Pair (Pair "/a" "/a") (Some ""))
    (Cons (Pair (Pair "/" "/") (Some "")) (Cons (Pair (Pair "/" "/a/b") (Some "a/b")) (Cons (Pair (Pair "/a/b" "/a") (None))
    (Cons (Pair (Pair "/a" "/b/a") (None)) (Cons (Pair (Pair "/a" "/") (None)) (Cons (Pair (Pair "/a/b" "/a/bc/d") (None))
    (Cons (Pair (Pair "/a/" "/a/b") (Some "b")) (Cons (Pair (Pair "/a/" "/b") (None)) (Cons (Pair (Pair "/" "a") (None))
    (Cons (Pair (Pair "/h/.local/site" "/h/.local/site/a.txt") (Some "a.txt")) (Cons (Pair (Pair "/a" "/a/.env") (Some ".env"))
    (Nil)))))))))))))))))))
; Canonical path target relative to root (a canonical path too) when it is root or lies under it
; on a "/" boundary: (Some "") for root itself, (Some "b/c") for root/b/c, None otherwise, so
; "/a" holds "/a/b" but not "/ab". A root ending in "/" (canonical, only "/" does) is its own
; prefix, so "/" holds every absolute path. Only the part below root comes back: files checks
; it with internal.safe-rel, and root's own path ("/h/.local/site") is never checked.
(def internal.rel-under : (-> String String (! [exn] (Option String))) (fn (root target)
  (if (eq root target) (Some "")
    (let ((pre (if (ends-with "/" root) root (string-append root "/"))))
      (if (starts-with pre target)
        (Some (substring (string-length pre) (string-length target) target))
        (None))))))

; The extensions files knows, in lower case, with their Content-Types (internal.content-type).
(def internal.content-types (let ((text (fn (t) (string-append t "; charset=utf-8"))))
  (Cons (Pair "html" (text "text/html")) (Cons (Pair "htm" (text "text/html")) (Cons (Pair "css" (text "text/css"))
  (Cons (Pair "js" (text "text/javascript")) (Cons (Pair "mjs" (text "text/javascript")) (Cons (Pair "json" "application/json")
  (Cons (Pair "txt" (text "text/plain")) (Cons (Pair "svg" "image/svg+xml") (Cons (Pair "png" "image/png")
  (Cons (Pair "jpg" "image/jpeg") (Cons (Pair "jpeg" "image/jpeg") (Cons (Pair "gif" "image/gif")
  (Cons (Pair "webp" "image/webp") (Cons (Pair "ico" "image/x-icon") (Cons (Pair "wasm" "application/wasm")
  (Nil))))))))))))))))))

; Test-only: whether content-type function ct gives each path its Content-Type.
(def internal.content-type-examples (fn (ct) (all (fn (x) (match x ((Pair s r) (eq (ct s) r))))
    (Cons (Pair "a.html" "text/html; charset=utf-8") (Cons (Pair "a.htm" "text/html; charset=utf-8")
    (Cons (Pair "d/s.css" "text/css; charset=utf-8") (Cons (Pair "a.js" "text/javascript; charset=utf-8") (Cons (Pair "a.mjs" "text/javascript; charset=utf-8")
    (Cons (Pair "a.json" "application/json") (Cons (Pair "a.txt" "text/plain; charset=utf-8") (Cons (Pair "a.svg" "image/svg+xml")
    (Cons (Pair "a.png" "image/png") (Cons (Pair "a.jpg" "image/jpeg") (Cons (Pair "a.jpeg" "image/jpeg") (Cons (Pair "a.gif" "image/gif")
    (Cons (Pair "a.webp" "image/webp") (Cons (Pair "a.ico" "image/x-icon") (Cons (Pair "a.wasm" "application/wasm")
    (Cons (Pair "A.HTML" "text/html; charset=utf-8") (Cons (Pair "x.tar.gz" "application/octet-stream") (Cons (Pair "html" "application/octet-stream")
    (Cons (Pair ".css" "application/octet-stream") (Cons (Pair "css.d/x" "application/octet-stream") (Cons (Pair "a.png.txt" "text/plain; charset=utf-8")
    (Cons (Pair "a." "application/octet-stream")
    (Nil))))))))))))))))))))))))))
(spec internal.content-types : (List (Pair String String))
  (prop table (fn () (eq internal.content-types
    (Cons (Pair "html" "text/html; charset=utf-8") (Cons (Pair "htm" "text/html; charset=utf-8") (Cons (Pair "css" "text/css; charset=utf-8")
    (Cons (Pair "js" "text/javascript; charset=utf-8") (Cons (Pair "mjs" "text/javascript; charset=utf-8") (Cons (Pair "json" "application/json")
    (Cons (Pair "txt" "text/plain; charset=utf-8") (Cons (Pair "svg" "image/svg+xml") (Cons (Pair "png" "image/png")
    (Cons (Pair "jpg" "image/jpeg") (Cons (Pair "jpeg" "image/jpeg") (Cons (Pair "gif" "image/gif")
    (Cons (Pair "webp" "image/webp") (Cons (Pair "ico" "image/x-icon") (Cons (Pair "wasm" "application/wasm")
    (Nil))))))))))))))))))))
(spec internal.content-type : (-> String (! [exn] String))
  (prop examples (fn () (internal.content-type-examples internal.content-type))))
; The Content-Type files sends for path p, by the extension of its last segment (path-ext, in
; any case): one of internal.content-types, else application/octet-stream.
(def internal.content-type : (-> String (! [exn] String)) (fn (p)
  (match (option-map internal.lower (path-ext p))
    ((Some x) (unwrap-or "application/octet-stream"
                (option-map (fn (e) (match e ((Pair _ t) t))) (find (fn (e) (match e ((Pair k _) (eq k x)))) internal.content-types))))
    ((None) "application/octet-stream"))))

; (files root): a handler serving the file root/REST, REST being the request's rest param
; (route it as (route-get "/static/*rest" (files "public")); root "" is the working directory,
; "."). real-path canonicalises root and root/REST, and the target's path below root
; (internal.rel-under) must be under root and pass internal.safe-rel too, else 404: no symlink
; out of root, and no dotfile reached through a symlink. Then file-info decides: a directory is
; 404. Any real-path or file-info error but PermissionDenied (not found, a path through a
; regular file, a name too long, a symlink loop, a refused path) is 404; PermissionDenied is
; 403 there and from read-file-bytes; read-file-bytes' other errors are 500. See its notes.
(def files : (forall (e) (-> String (! [] (-> ServerRequest (! [div exn io | e] (ServerResponse [io | e])))))) (fn (root) (fn (req)
  (match (option-bind internal.safe-rel (req-param "rest" req))
    ((None) not-found)
    ((Some rel) (let ((forbidden (text 403 "Forbidden")) (base (if (eq root "") "." root)))
      (match (real-path base)
        ((Err (PermissionDenied)) forbidden)
        ((Err _) not-found)
        ((Ok top) (match (real-path (path-join base rel))
          ((Err (PermissionDenied)) forbidden)
          ((Err _) not-found)
          ((Ok p) (match (option-bind internal.safe-rel (internal.rel-under top p))
            ((None) not-found)
            ((Some _) (match (file-info p)
              ((Ok (FileInfo _ dir _)) (if dir not-found
                (match (read-file-bytes p)
                  ((Ok b) (bytes 200 (internal.content-type rel) b))
                  ((Err (NotFound)) not-found)
                  ((Err (IsDirectory)) not-found)
                  ((Err (PermissionDenied)) forbidden)
                  ((Err _) (text 500 "Internal Server Error")))))
              ((Err (PermissionDenied)) forbidden)
              ((Err _) not-found))))))))))))))

; ---------------------------------------------------------------- middleware

; A middleware takes a handler and gives one. Those that add effects (recover's io, timeout-each's
; async) give a handler whose responses carry the larger row too, so their body producers are
; restated at it: internal.with-io and internal.with-async do that, leaving the response as it was.

; r with its row widened by io: the status, headers and a Full body as they are, a Chunks
; producer called through as it is.
(def internal.with-io : (forall (e) (-> (ServerResponse e) (! [] (ServerResponse [io | e])))) (fn (r)
  (match r ((SrvResponse c hs body) (SrvResponse c hs (match body
    ((BodyFull b) (BodyFull b))
    ((BodyChunks f) (BodyChunks (the (-> Unit (! [div exn io | e] (Option Bytes))) (fn () (f unit)))))))))))

; r with its row widened by async, as internal.with-io.
(def internal.with-async : (forall (e) (-> (ServerResponse e) (! [] (ServerResponse [async | e])))) (fn (r)
  (match r ((SrvResponse c hs body) (SrvResponse c hs (match body
    ((BodyFull b) (BodyFull b))
    ((BodyChunks f) (BodyChunks (the (-> Unit (! [div exn async | e] (Option Bytes))) (fn () (f unit)))))))))))

; Test-only: a handler answering with the request's path as text.
(def internal.echo (fn (req) (text 200 (req-path req))))
; Test-only: a handler that panics with "boom".
(def internal.boom (fn (req) (let ((u (panic "boom"))) (text 200 "unreachable"))))
; Test-only: a GET request for path p.
(def internal.get (fn (p) (make-request "GET" p (Nil) #x"")))
; Test-only: middleware adding the header x-W: 1, W the generated word w as internal.word makes it.
(def internal.add (fn (w) (fn (h) (fn (req) (with-header (string-append "x-" (internal.word w)) "1" (h req))))))
; Test-only: the identity middleware, eta-expanded. The store keeps one source per member hash,
; so a user's definition with the same hash shows this one's parameter names in debug frames:
; (fn (h) h) would collide with every identity function (alang-mcp's
; a_mismatch_on_a_polymorphic_local_says_why). Eta-expansion only narrows that: a user's own
; (fn (f) (fn (x) (f x))) still collides (a store follow-up).
(def internal.ident (fn (h) (fn (req) (h req))))
; Test-only: what handler h answers req, as data: status, headers and body bytes.
(def internal.seen (fn (h req) (match (h req) ((SrvResponse s hs b) (Pair s (Pair hs (internal.body-bytes (SrvResponse s hs b))))))))

(spec wrap : (forall (e1 e2 e3) (-> (-> (-> ServerRequest (! [div exn | e2] (ServerResponse e2))) (! [] (-> ServerRequest (! [div exn | e3] (ServerResponse e3))))) (-> (-> ServerRequest (! [div exn | e1] (ServerResponse e1))) (! [] (-> ServerRequest (! [div exn | e2] (ServerResponse e2))))) (! [] (-> (-> ServerRequest (! [div exn | e1] (ServerResponse e1))) (! [] (-> ServerRequest (! [div exn | e3] (ServerResponse e3))))))))
  (prop examples (fn () (let ((req (internal.get "/p")))
    (all (fn (x) x)
      (Cons (eq (internal.seen ((wrap (internal.add "a") (internal.add "b")) internal.echo) req)
                (Pair 200 (Pair (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "x-b" "1") (Cons (Pair "x-a" "1") (Nil)))) (string->bytes "/p"))))
      (Cons (eq (resp-status ((wrap (limit-body 0) (cors "*")) internal.echo (make-request "POST" "/" (Nil) #x"61"))) 413)
      (Cons (eq (resp-headers ((wrap (cors "*") (limit-body 0)) internal.echo (make-request "POST" "/" (Nil) #x"61")))
                (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "Access-Control-Allow-Origin" "*") (Nil))))
      (Nil)))))))))
; (wrap outer inner): the middleware that applies inner first, then outer: ((wrap outer inner) h)
; is (outer (inner h)), so a request passes through outer, then inner, then h.
(def wrap : (forall (e1 e2 e3) (-> (-> (-> ServerRequest (! [div exn | e2] (ServerResponse e2))) (! [] (-> ServerRequest (! [div exn | e3] (ServerResponse e3))))) (-> (-> ServerRequest (! [div exn | e1] (ServerResponse e1))) (! [] (-> ServerRequest (! [div exn | e2] (ServerResponse e2))))) (! [] (-> (-> ServerRequest (! [div exn | e1] (ServerResponse e1))) (! [] (-> ServerRequest (! [div exn | e3] (ServerResponse e3))))))))
  (fn (outer inner) (fn (h) (outer (inner h)))))

(spec internal.escape-controls : (-> String (! [exn] String))
  (prop clean (fn (s) (let ((t (internal.as-value s))) (eq (internal.escape-controls t) t))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.escape-controls "a\nb") "a\\x0ab")
    (Cons (eq (internal.escape-controls "\r") "\\x0d")
    (Cons (eq (internal.escape-controls "a\tb é") "a\tb é")
    (Cons (eq (internal.escape-controls (from-chars (Cons (int->char 0) (Cons (int->char 31) (Cons (int->char 127) (Cons (int->char 32) (Nil))))))) "\\x00\\x1f\\x7f ")
    (Cons (eq (internal.escape-controls (from-chars (Cons (int->char 16) (Cons (int->char 25) (Cons (int->char 27) (Nil)))))) "\\x10\\x19\\x1b")
    (Nil))))))))))
; s with each control character but tab (each char internal.value-char? refuses: below 32, or
; 127) written as \xNN, two lower-case hex digits, so a logged line stays one line.
(def internal.escape-controls : (-> String (! [exn] String)) (fn (s)
  (let ((digit (fn (d) (char->string (int->char (if (< d 10) (+ 48 d) (+ 87 d)))))))
    (join "" (map (fn (c) (if (internal.value-char? c) (char->string c)
                            (let ((k (char->int c))) (string-append "\\x" (string-append (digit (/ k 16)) (digit (% k 16)))))))
                  (chars s))))))

(spec internal.fault-line : (-> String String String String (! [exn] String))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.fault-line "GET" "/a" "eval.panic" "boom") "500 GET /a: eval.panic: boom")
    (Cons (eq (internal.fault-line "POST" "*" "eval.div_by_zero" "") "500 POST *: eval.div_by_zero: ")
    (Cons (eq (internal.fault-line "GET" "/a" "eval.panic" "a\nb") "500 GET /a: eval.panic: a\\x0ab")
    (Cons (eq (internal.fault-line "GET" "/a\r" "eval.panic" "\r") "500 GET /a\\x0d: eval.panic: \\x0d")
    (Cons (eq (internal.fault-line "GET" "/" "eval.panic" "a\tb") "500 GET /: eval.panic: a\tb")
    (Nil))))))))))
; "500 METHOD PATH: CODE: MESSAGE" (plan A15), with control characters in the path and message
; escaped (internal.escape-controls): a panic message holding "\n" cannot forge a log line.
(def internal.fault-line : (-> String String String String (! [exn] String)) (fn (method path code message)
  (join "" (Cons "500 " (Cons method (Cons " " (Cons (internal.escape-controls path) (Cons ": " (Cons code (Cons ": " (Cons (internal.escape-controls message) (Nil))))))))))))

(spec internal.abort-line : (-> String String String String (! [exn] String))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.abort-line "GET" "/a" "eval.panic" "mid") "abort GET /a: eval.panic: mid")
    (Cons (eq (internal.abort-line "HEAD" "*" "eval.div_by_zero" "") "abort HEAD *: eval.div_by_zero: ")
    (Cons (eq (internal.abort-line "GET" "/a\n" "eval.panic" "x\ry") "abort GET /a\\x0a: eval.panic: x\\x0dy")
    (Cons (eq (internal.abort-line "GET" "/" "eval.panic" "a\tb") "abort GET /: eval.panic: a\tb")
    (Nil))))))))
  ; The same line as fault-line's but for its first word.
  (prop like-fault-line (fn (m p c msg) (let ((a (internal.abort-line m p c msg)) (f (internal.fault-line m p c msg)))
    (eq (string-append "abort" (substring 3 (string-length f) f)) a)))))
; "abort METHOD PATH: CODE: MESSAGE": a fault in a Chunks producer once the 200's head has gone
; out (internal.send-pieces), so the line says the response was aborted, not answered with a
; 500; escaped as internal.fault-line escapes.
(def internal.abort-line : (-> String String String String (! [exn] String)) (fn (method path code message)
  (join "" (Cons "abort " (Cons method (Cons " " (Cons (internal.escape-controls path) (Cons ": " (Cons code (Cons ": " (Cons (internal.escape-controls message) (Nil))))))))))))

(spec internal.hex-size : (-> Int (! [exn] String))
  (prop examples (fn () (all (fn (p) (match p ((Pair n s) (eq (internal.hex-size n) s))))
    (Cons (Pair 0 "0") (Cons (Pair 1 "1") (Cons (Pair 9 "9") (Cons (Pair 10 "a") (Cons (Pair 15 "f") (Cons (Pair 16 "10")
    (Cons (Pair 255 "ff") (Cons (Pair 256 "100") (Cons (Pair 4096 "1000") (Cons (Pair 65535 "ffff") (Cons (Pair 16777216 "1000000")
    (Cons (Pair 4611686018427387903 "3fffffffffffffff") (Nil))))))))))))))))
  ; N4's client reads it back as the same size (internal.chunk-size, a chunk-size line).
  (prop round-trip (fn (k) (let ((n (if (< k 0) (- -1 k) k)))
    (eq (internal.chunk-size (string->bytes (internal.hex-size n)) 4611686018427387903) (Some (Some n))))))
  ; Lower-case hex digits, no leading zero (but "0" itself).
  (prop canonical (fn (k) (let ((s (internal.hex-size (if (< k 0) (- -1 k) k))))
    (if (all (fn (c) (contains (char->string c) "0123456789abcdef")) (chars s))
      (if (starts-with "0" s) (eq s "0") true)
      false)))))
; n (at least 0) in hex, as a chunk-size line writes it (plan A12): lower-case digits, no leading
; zeros, "0" for 0. Nibbles from the top of 64 bits, the leading zero ones dropped.
(def internal.hex-size : (-> Int (! [exn] String)) (fn (n)
  (let ((ds (fold (fn (acc i) (let ((d (% (shift-right (* 4 (- 15 i)) n) 16)))
                                 (match acc ((Nil) (if (eq d 0) acc (Cons d acc))) (_ (Cons d acc)))))
                  (Nil) (range 0 16))))
    (match ds
      ((Nil) "0")
      (_ (from-chars (reverse (map (fn (d) (int->char (if (< d 10) (+ 48 d) (+ 87 d)))) ds))))))))

(spec internal.log-line : (-> String String Int Int (! [] String))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (internal.log-line "GET" "/a" 200 3) "GET /a 200 3ms")
    (Cons (eq (internal.log-line "DELETE" "/u/a%20b" 404 0) "DELETE /u/a%20b 404 0ms")
    (Cons (eq (internal.log-line "POST" "/" 500 1250) "POST / 500 1250ms")
    (Nil))))))))
; "METHOD PATH STATUS MSms" (plan A15).
(def internal.log-line : (-> String String Int Int (! [] String)) (fn (method path status ms)
  (string-append (join " " (Cons method (Cons path (Cons (from-int status) (Cons (from-int ms) (Nil)))))) "ms")))

; A spec's properties see e at [], where the log cannot keep lines in a Ref: one that panics with
; the line it gets shows the line (the panic escapes, since the log runs outside catch-fault)
; and, for a handler that does not fail, that the log is not called. The law
; internal.recover-logs-once counts the lines with a Ref.
(spec internal.recover-with : (forall (e) (-> (-> String (! [div exn | e] Unit)) (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e))))))
  (prop passes (fn (w) (let ((p (string-append "/" (internal.word w))))
    (eq (catch-fault (fn () (internal.seen (internal.recover-with (fn (l) (panic l)) internal.echo) (internal.get p))))
        (Ok (Pair 200 (Pair (internal.text-type "text/plain") (string->bytes p))))))))
  (prop faults (fn (w) (let ((p (string-append "/" (internal.word w))) (quiet (fn (l) unit)))
    (if (internal.resp-is ((internal.recover-with quiet internal.boom) (internal.get p)) 500 (internal.text-type "text/plain") (string->bytes "Internal Server Error"))
        (eq (catch-fault (fn () (resp-status ((internal.recover-with (fn (l) (panic l)) internal.boom) (make-request "PUT" p (Nil) #x"")))))
            (Err (Pair "eval.panic" (string-append "500 PUT " (string-append p ": eval.panic: boom")))))
        false))))
  (prop examples (fn () (let ((quiet (fn (l) unit)) (shout (fn (l) (panic l))))
    (all (fn (x) x)
      (Cons (eq (catch-fault (fn () (resp-status ((internal.recover-with shout internal.boom) (internal.get "/"))))) (Err (Pair "eval.panic" "500 GET /: eval.panic: boom")))
      (Cons (eq (catch-fault (fn () (resp-status ((internal.recover-with shout (fn (req) (text 200 (from-int (/ 1 0))))) (internal.get "/a")))))
                (Err (Pair "eval.panic" "500 GET /a: eval.div_by_zero: division by zero")))
      (Cons (internal.resp-is ((internal.recover-with quiet (fn (req) (status 204))) (internal.get "/")) 204 (Nil) #x"")
      (Nil)))))))))
; (internal.recover-with log h): h, but a fault while it computes its response (a panic, a
; division by zero, ...; catch-fault's set: not cancellation, a stack overflow, a budget or exit)
; is logged with log as internal.fault-line and answered with (text 500 "Internal Server Error").
; The server applies it outermost with its own log (plan A26); recover is it with eprintln.
(def internal.recover-with : (forall (e) (-> (-> String (! [div exn | e] Unit)) (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e)))))) (fn (log h) (fn (req)
  (match (catch-fault (fn () (h req)))
    ((Ok r) r)
    ((Err (Pair c m)) (let ((u (log (internal.fault-line (req-method req) (req-path req) c m)))) (text 500 "Internal Server Error")))))))

; (recover h): h, but a fault while it computes its response is printed to stderr (eprintln) as
; "500 GET /a: eval.panic: boom" and answered with (text 500 "Internal Server Error").
(def recover : (forall (e) (-> (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn io | e] (ServerResponse [io | e])))))) (fn (h)
  (internal.recover-with (the (-> String (! [div exn io | e] Unit)) (fn (line) (eprintln line))) (fn (req) (internal.with-io (h req))))))

; Test-only: a handler that sleeps 50 ms, then answers "late".
(def internal.slow (fn (req) (let ((u (sleep 50))) (ok "late"))))

; A spec's properties see e at [], where a handler cannot sleep: the law internal.timeout-answers-504
; runs a slow one.
(spec timeout-each : (forall (e) (-> Int (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn async | e] (ServerResponse [async | e]))))))
  (prop passes (fn (w) (let ((p (string-append "/" (internal.word w))))
    (eq (internal.seen (timeout-each 1000 internal.echo) (internal.get p)) (internal.seen internal.echo (internal.get p))))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (internal.panicked? (catch-fault (fn () (resp-status ((timeout-each 1000 internal.boom) (internal.get "/"))))))
    (Cons (eq (resp-headers ((timeout-each 1000 (fn (req) (with-header "X" "1" (status 201)))) (internal.get "/"))) (Cons (Pair "X" "1") (Nil)))
    (Nil)))))))
; (timeout-each ms h): h, but a response h has not given within ms milliseconds is 504
; (text 504 "Gateway Timeout"), h being unwound on its own task (within). A fault in h is not caught.
(def timeout-each : (forall (e) (-> Int (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn async | e] (ServerResponse [async | e])))))) (fn (ms h) (fn (req)
  (match (within ms (fn () (h req)))
    ((Some r) (internal.with-async r))
    ((None) (text 504 "Gateway Timeout"))))))

; Test-only: a handler answering with the length of the request's body.
(def internal.body-length (fn (req) (text 200 (from-int (bytes-length (req-body req))))))

(spec limit-body : (forall (e) (-> Int (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e))))))
  (prop sizes (fn (b) (let ((n (bytes-length b)) (call (fn (k body) (internal.seen (limit-body k internal.body-length) (make-request "POST" "/" (Nil) body)))))
    (if (eq (call n b) (internal.seen internal.body-length (make-request "POST" "/" (Nil) b)))
        (eq (call n (bytes-append b #x"00")) (Pair 413 (Pair (internal.text-type "text/plain") (string->bytes "Content Too Large"))))
        false))))
  (prop examples (fn () (let ((call (fn (k body) (resp-status ((limit-body k internal.body-length) (make-request "POST" "/" (Nil) body))))))
    (all (fn (x) x)
      (Cons (eq (call 0 #x"") 200) (Cons (eq (call 0 #x"61") 413) (Cons (eq (call 2 #x"6162") 200) (Cons (eq (call 2 #x"616263") 413)
      (Cons (eq (call -1 #x"") 200) (Cons (eq (call -1 #x"61") 413)
      (Nil))))))))))))
; (limit-body n h): h for a request whose body is at most n bytes (a negative n counts as 0);
; a longer one is (text 413 "Content Too Large") without calling h.
(def limit-body : (forall (e) (-> Int (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e)))))) (fn (n h) (fn (req)
  (if (> (bytes-length (req-body req)) (max 0 n)) (text 413 "Content Too Large") (h req)))))

; The methods a CORS preflight answer allows.
(def internal.cors-methods "GET, HEAD, POST, PUT, PATCH, DELETE, OPTIONS")

(spec internal.vary-add : (forall (e) (-> String (ServerResponse e) (! [exn] (ServerResponse e))))
  (prop examples (fn () (let ((vary (fn (hs) (resp-headers (internal.vary-add "Origin" (SrvResponse 200 hs (BodyFull #x"")))))))
    (all (fn (x) x)
      (Cons (eq (vary (Nil)) (Cons (Pair "Vary" "Origin") (Nil)))
      (Cons (eq (vary (Cons (Pair "vary" "Accept-Encoding") (Cons (Pair "A" "1") (Nil)))) (Cons (Pair "A" "1") (Cons (Pair "Vary" "Accept-Encoding, Origin") (Nil))))
      (Cons (eq (vary (Cons (Pair "Vary" "a") (Cons (Pair "VARY" " b ") (Nil)))) (Cons (Pair "Vary" "a, b, Origin") (Nil)))
      (Cons (eq (vary (Cons (Pair "Vary" "Accept, origin") (Nil))) (Cons (Pair "Vary" "Accept, origin") (Nil)))
      (Cons (eq (vary (Cons (Pair "Vary" "*") (Nil))) (Cons (Pair "Vary" "*") (Nil)))
      (Cons (eq (vary (Cons (Pair "Vary" "") (Nil))) (Cons (Pair "Vary" "Origin") (Nil)))
      (Cons (eq (resp-headers (internal.vary-add "X-Y" (SrvResponse 200 (Cons (Pair "Vary" "origin, x-y") (Nil)) (BodyFull #x"")))) (Cons (Pair "Vary" "origin, x-y") (Nil)))
      (Cons (eq (resp-headers (internal.vary-add "X-Y" (SrvResponse 200 (Cons (Pair "Vary" "Origin") (Nil)) (BodyFull #x"")))) (Cons (Pair "Vary" "Origin, X-Y") (Nil)))
      (Nil))))))))))))))
; r with name added to its Vary: every Vary header's values joined with ", ", then name, as one
; Vary header, last; r as it is when one of the values (each trimmed) is name (in any case) or *.
(def internal.vary-add : (forall (e) (-> String (ServerResponse e) (! [exn] (ServerResponse e)))) (fn (name r)
  (let ((vs (filter (fn (v) (not (eq v ""))) (concat-map (fn (p) (match p ((Pair k v) (if (eq (internal.lower k) "vary") (map internal.trim-ows (split "," v)) (Nil)))))
                                                         (resp-headers r)))))
    (if (any (fn (v) (any (fn (x) (eq (internal.lower v) x)) (Cons (internal.lower name) (Cons "*" (Nil))))) vs) r
      (with-header "Vary" (join ", " (append vs (Cons name (Nil)))) r)))))

; Test-only: an OPTIONS request with the headers hs.
(def internal.options (fn (hs) (make-request "OPTIONS" "/" hs #x"")))

(spec cors : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e))))))
  (prop simple (fn (w) (let ((o (string-append "https://" (internal.word w))))
    (internal.resp-is ((cors o internal.echo) (internal.get "/x")) 200
      (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "Access-Control-Allow-Origin" o) (Cons (Pair "Vary" "Origin") (Nil))))
      (string->bytes "/x")))))
  (prop preflight (fn (w) (let ((o (string-append "https://" (internal.word w))) (m (internal.word w)))
    (internal.resp-is ((cors o (fn (req) (text 500 "called"))) (internal.options (Cons (Pair "Origin" o) (Cons (Pair "Access-Control-Request-Method" m) (Nil))))) 204
      (Cons (Pair "Access-Control-Allow-Methods" internal.cors-methods) (Cons (Pair "Access-Control-Max-Age" "600")
      (Cons (Pair "Access-Control-Allow-Origin" o) (Cons (Pair "Vary" "Origin, Access-Control-Request-Headers") (Nil)))))
      #x""))))
  (prop examples (fn () (let ((star (cors "*" internal.echo)) (one (cors "https://a.example" internal.echo))
                              (hdr (fn (h r) (resp-headers (h r)))))
    (all (fn (x) x)
      (Cons (eq (hdr star (internal.get "/")) (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "Access-Control-Allow-Origin" "*") (Nil))))
      (Cons (internal.resp-is (star (internal.options (Cons (Pair "access-control-request-method" "PUT") (Cons (Pair "Access-Control-Request-Headers" "x-a, content-type") (Nil))))) 204
              (Cons (Pair "Access-Control-Allow-Methods" internal.cors-methods) (Cons (Pair "Access-Control-Allow-Headers" "x-a, content-type")
              (Cons (Pair "Access-Control-Max-Age" "600") (Cons (Pair "Access-Control-Allow-Origin" "*") (Cons (Pair "Vary" "Access-Control-Request-Headers") (Nil)))))) #x"")
      (Cons (eq (hdr one (internal.options (Cons (Pair "Access-Control-Request-Method" "GET") (Nil))))
                (Cons (Pair "Access-Control-Allow-Methods" internal.cors-methods) (Cons (Pair "Access-Control-Max-Age" "600")
                (Cons (Pair "Access-Control-Allow-Origin" "https://a.example") (Cons (Pair "Vary" "Origin, Access-Control-Request-Headers") (Nil))))))
      ; an OPTIONS request without Access-Control-Request-Method is not a preflight: the handler answers
      (Cons (internal.resp-is (one (internal.options (Cons (Pair "Origin" "https://a.example") (Nil)))) 200
              (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "Access-Control-Allow-Origin" "https://a.example") (Cons (Pair "Vary" "Origin") (Nil))))
              (string->bytes "/"))
      ; only an OPTIONS request is a preflight: a GET with Access-Control-Request-Method goes to the handler
      (Cons (eq (resp-status (one (make-request "GET" "/" (Cons (Pair "Access-Control-Request-Method" "GET") (Nil)) #x""))) 200)
      ; the handler's own Allow-Origin is replaced, its Vary kept
      (Cons (eq (hdr (cors "https://a.example" (fn (req) (with-header "Vary" "Accept" (with-header "access-control-allow-origin" "https://evil.example" (status 200))))) (internal.get "/"))
                (Cons (Pair "Access-Control-Allow-Origin" "https://a.example") (Cons (Pair "Vary" "Accept, Origin") (Nil))))
      ; a requested header list with a control byte (one the parser lets through) is not echoed
      (Cons (eq (hdr star (internal.options (Cons (Pair "Access-Control-Request-Method" "GET") (Cons (Pair "Access-Control-Request-Headers" (string-append "a" (char->string (int->char 1)))) (Nil)))))
                (Cons (Pair "Access-Control-Allow-Methods" internal.cors-methods) (Cons (Pair "Access-Control-Max-Age" "600") (Cons (Pair "Access-Control-Allow-Origin" "*") (Cons (Pair "Vary" "Access-Control-Request-Headers") (Nil))))))
      (Nil)))))))))))))
; (cors origin h): h with CORS headers (spec §8.4): Access-Control-Allow-Origin: origin on
; every response (replacing h's own), and Origin added to Vary unless origin is "*"; a preflight
; (an OPTIONS request with Access-Control-Request-Method) is answered here with 204, Allow-Methods,
; Allow-Headers echoing Access-Control-Request-Headers (when sent) and Max-Age 600, h not called,
; and Access-Control-Request-Headers added to Vary (after Origin).
(def cors : (forall (e) (-> String (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn | e] (ServerResponse e)))))) (fn (origin h) (fn (req)
  (let ((allow (fn (r) (let ((a (with-header "Access-Control-Allow-Origin" origin r))) (if (eq origin "*") a (internal.vary-add "Origin" a))))))
    (if (if (eq (req-method req) "OPTIONS") (is-some (req-header "Access-Control-Request-Method" req)) false)
      (let ((base (with-header "Access-Control-Allow-Methods" internal.cors-methods (status 204))))
        (internal.vary-add "Access-Control-Request-Headers" (allow (with-header "Access-Control-Max-Age" "600"
          (match (req-header "Access-Control-Request-Headers" req)
            ((Some hs) (if (internal.clean-value? hs) (with-header "Access-Control-Allow-Headers" hs base) base))
            ((None) base))))))
      (allow (h req)))))))

; (log-requests h): h, printing a line per request to stderr (eprintln) once h has answered:
; "GET /a 200 3ms", the time from the request reaching it to h's answer (now-ms; a Chunks body
; is sent later and not counted). A request whose handler faults prints nothing here.
(def log-requests : (forall (e) (-> (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn io async | e] (ServerResponse [io async | e])))))) (fn (h) (fn (req)
  (let ((t0 (now-ms)))
    (let ((r (h req)))
      (let ((u (eprintln (internal.log-line (req-method req) (req-path req) (resp-status r) (- (now-ms) t0)))))
        (internal.with-io (internal.with-async r))))))))

; ---------------------------------------------------------------- the connection core

; What a read gives (plan A16): bytes (never empty), the peer's end, or no byte in time.
(data internal.Read (internal.Got Bytes) (internal.Eof) (internal.TimedOut))

; A connection as the core sees it (plan A16, A28): read (true between requests), write (false
; once the peer is gone), mark (true: idle, false: busy; gives the stopping flag), log, and
; linger (the connection is closing after a response, with the client's input maybe unread: shut
; the write side and drain what the client still sends for a short while, so the close does not
; reset the connection and destroy the response before the client has read it). The socket
; shell is internal.sock-io; internal.mem-io is the in-memory one the laws use.
(data (internal.Io e) (internal.Io (-> Bool (! [div exn | e] internal.Read)) (-> Bytes (! [div exn | e] Bool)) (-> Bool (! [div exn | e] Bool)) (-> String (! [div exn | e] Unit)) (-> Unit (! [div exn | e] Unit))))

; max-head, max-body, request-timeout ms, idle-timeout ms, max-connections (plan A24).
(data ServerOpts (ServerOpts Int Int Int Int Int))

; How a response's body goes out (plan A12): nothing; these bytes; a Chunks producer's pieces
; chunked (HTTP/1.1); or as they come, the connection closing after them (HTTP/1.0).
(data (internal.Send e) (internal.SendNone) (internal.SendBytes Bytes) (internal.SendChunked (-> Unit (! [div exn | e] (Option Bytes)))) (internal.SendRaw (-> Unit (! [div exn | e] (Option Bytes)))))

; A response ready to write: its head, its body, and whether the connection stays open.
(data (internal.Plan e) (internal.Plan Bytes (internal.Send e) Bool))

(spec server-defaults : ServerOpts
  (prop examples (fn () (eq server-defaults (ServerOpts 16384 16777216 30000 5000 1024)))))
; max-head 16 KiB, max-body 16 MiB, request-timeout 30 s, idle-timeout 5 s, 1024 connections.
(def server-defaults : ServerOpts (ServerOpts 16384 16777216 30000 5000 1024))

(spec server-opts : (-> Int Int Int Int Int (! [] ServerOpts))
  (prop fields (fn (a b c d k) (eq (server-opts a b c d k) (ServerOpts a b c d (max 1 k)))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (server-opts 1024 2048 200 100 2) (ServerOpts 1024 2048 200 100 2))
    (Cons (eq (server-opts 1 2 3 4 0) (ServerOpts 1 2 3 4 1))
    (Cons (eq (server-opts 1 2 3 4 -5) (ServerOpts 1 2 3 4 1))
    (Nil))))))))
; (server-opts max-head max-body request-timeout idle-timeout max-connections), max-connections
; at least 1.
(def server-opts : (-> Int Int Int Int Int (! [] ServerOpts)) (fn (max-head max-body request-timeout idle-timeout max-connections)
  (ServerOpts max-head max-body request-timeout idle-timeout (max 1 max-connections))))

(def internal.max-head : (-> ServerOpts (! [] Int)) (fn (o) (match o ((ServerOpts x _ _ _ _) x))))
(def internal.max-body : (-> ServerOpts (! [] Int)) (fn (o) (match o ((ServerOpts _ x _ _ _) x))))
(def internal.request-timeout : (-> ServerOpts (! [] Int)) (fn (o) (match o ((ServerOpts _ _ x _ _) x))))
(def internal.idle-timeout : (-> ServerOpts (! [] Int)) (fn (o) (match o ((ServerOpts _ _ _ x _) x))))
(def internal.max-connections : (-> ServerOpts (! [] Int)) (fn (o) (match o ((ServerOpts _ _ _ _ x) x))))

; Test-only: a request for keep? and plan: method m, version minor, headers hs.
(def internal.req-v (fn (m minor hs) (SrvRequest m "/" "" (Nil) (Cons (Pair "Host" "h") hs) #x"" (Pair "" 0) minor (Nil))))
(def internal.conn-close (Cons (Pair "Connection" "close") (Nil)))
(def internal.conn-keep (Cons (Pair "Connection" "keep-alive") (Nil)))

(spec internal.keep? : (forall (e) (-> Bool ServerRequest (ServerResponse e) (! [exn] Bool)))
  (prop examples (fn () (let ((full (text 200 "x")) (chunks (stream 200 "x/y" (fn () (None)))))
    (all (fn (x) (match x ((Pair (Pair stop (Pair req resp)) want) (eq (internal.keep? stop req resp) want))))
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 1 (Nil)) full)) true)
      (Cons (Pair (Pair true (Pair (internal.req-v "GET" 1 (Nil)) full)) false)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 1 internal.conn-close) full)) false)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 1 (Cons (Pair "connection" "keep-alive, Close") (Nil))) full)) false)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 1 (Nil)) (with-header "Connection" "close" full))) false)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 1 (Nil)) (with-header "Connection" "keep-alive" full))) true)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 0 (Nil)) full)) false)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 0 internal.conn-keep) full)) true)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 0 (Cons (Pair "CONNECTION" "Keep-Alive") (Nil))) full)) true)
      (Cons (Pair (Pair true (Pair (internal.req-v "GET" 0 internal.conn-keep) full)) false)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 0 internal.conn-keep) chunks)) true)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 1 (Nil)) chunks)) true)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 0 internal.conn-keep) (with-header "Connection" "close" full))) false)
      (Cons (Pair (Pair false (Pair (internal.req-v "GET" 1 (Cons (Pair "Connection" "closed") (Nil))) full)) true)
      (Nil))))))))))))))))))))
; Whether the connection stays open after resp answers req (plan A13): not when the server is
; stopping, either side sent Connection: close, or the request is HTTP/1.0 without Connection:
; keep-alive. A body sent close-delimited (Chunks to HTTP/1.0) closes it too: internal.plan
; decides that once it knows what it sends (a 204, 304 or HEAD answer sends no body).
(def internal.keep? : (forall (e) (-> Bool ServerRequest (ServerResponse e) (! [exn] Bool))) (fn (stopping req resp)
  (if stopping false
    (if (internal.connection-has (req-headers req) "close") false
      (if (internal.connection-has (resp-headers resp) "close") false
        (if (eq (req-version req) 1) true (internal.connection-has (req-headers req) "keep-alive")))))))

; The framing headers the server owns (plan A12), in lower case.
(def internal.framing-names (Cons "content-length" (Cons "transfer-encoding" (Cons "connection" (Nil)))))

(spec internal.bad-response : (forall (e) (-> (ServerResponse e) (! [exn] (Option String))))
  (prop examples (fn () (all (fn (x) (match x ((Pair r want) (eq (internal.bad-response r) want))))
    (Cons (Pair (text 200 "x") (None)) (Cons (Pair (status 100) (Some "status 100")) (Cons (Pair (status 599) (None)) (Cons (Pair (status 199) (Some "status 199"))
    (Cons (Pair (status 99) (Some "status 99")) (Cons (Pair (status 600) (Some "status 600")) (Cons (Pair (status -1) (Some "status -1"))
    (Cons (Pair (SrvResponse 200 (Cons (Pair "X" "a\tb") (Nil)) (BodyFull #x"")) (None))
    (Cons (Pair (SrvResponse 200 (Cons (Pair "X" "a\r\nY: 1") (Nil)) (BodyFull #x"")) (Some "header X"))
    (Cons (Pair (SrvResponse 200 (Cons (Pair "A" "1") (Cons (Pair "a b" "1") (Nil))) (BodyFull #x"")) (Some "header a b"))
    (Cons (Pair (SrvResponse 200 (Cons (Pair "" "1") (Nil)) (BodyFull #x"")) (Some "header "))
    (Cons (Pair (bytes 200 "text/x\n" #x"") (Some "header Content-Type"))
    (Cons (Pair (SrvResponse 200 (Cons (Pair "Content-Length" "\r") (Cons (Pair "connection" "\n") (Nil))) (BodyFull #x"")) (None))
    (Nil))))))))))))))))))
; Why the server cannot write r as it is (plan A12), or None: a status outside 200..=599 (an
; interim 1xx is the server's own to send: 100 Continue; a handler gives a final response), or a
; header it writes (any but the framing ones it drops) whose name is not a token or whose value
; has a control byte other than tab (internal.clean-value?).
(def internal.bad-response : (forall (e) (-> (ServerResponse e) (! [exn] (Option String)))) (fn (r)
  (match r ((SrvResponse c hs _)
    (if (if (< c 200) true (> c 599)) (Some (string-append "status " (from-int c)))
      (option-map (fn (p) (match p ((Pair k _) (string-append "header " k))))
        (find (fn (p) (match p ((Pair k v) (if (internal.token? k) (not (internal.clean-value? v)) true))))
              (internal.without internal.framing-names hs))))))))

; Test-only: a plan as data: its head as text, its body (Pair kind bytes: "none", "bytes", or
; "chunked"/"raw" with the producer's first pieces), and keep.
(def internal.plan-seen (fn (p) (match p ((internal.Plan head send keep)
  (Pair (unwrap-or "?" (bytes->string head))
    (Pair (match send
            ((internal.SendNone) (Pair "none" #x""))
            ((internal.SendBytes b) (Pair "bytes" b))
            ((internal.SendChunked f) (Pair "chunked" (internal.first-pieces 1 (SrvResponse 200 (Nil) (BodyChunks f)))))
            ((internal.SendRaw f) (Pair "raw" (internal.first-pieces 1 (SrvResponse 200 (Nil) (BodyChunks f))))))
          keep))))))
(def internal.ab (fn () (Some #x"6162")))

(spec internal.plan : (forall (e) (-> Bool ServerRequest (ServerResponse e) (! [exn] (internal.Plan e))))
  (prop full (fn (b) (eq (internal.plan-seen (internal.plan false (internal.req-v "GET" 1 (Nil)) (bytes 200 "a/b" b)))
    (Pair (string-append "HTTP/1.1 200 OK\r\nContent-Type: a/b\r\nContent-Length: " (string-append (from-int (bytes-length b)) "\r\n\r\n"))
          (Pair (if (eq (bytes-length b) 0) (Pair "none" #x"") (Pair "bytes" b)) true)))))
  (prop examples (fn () (let ((get1 (internal.req-v "GET" 1 (Nil))) (get0 (internal.req-v "GET" 0 (Nil))) (get0k (internal.req-v "GET" 0 internal.conn-keep))
                              (head1 (internal.req-v "HEAD" 1 (Nil))) (chunks (stream 200 "x/y" (fn () (None))))
                              (see (fn (stop req resp) (internal.plan-seen (internal.plan stop req resp))))
                              (h500 "HTTP/1.1 500 Internal Server Error\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 21\r\n\r\n")
                              (b500 (Pair "bytes" (string->bytes "Internal Server Error"))))
    (all (fn (x) x)
      ; Full: Content-Length; keep-alive is the default, Connection: close when closing
      (Cons (eq (see false get1 (text 201 "hi")) (Pair "HTTP/1.1 201 Created\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\n\r\n" (Pair (Pair "bytes" #x"6869") true)))
      (Cons (eq (see true get1 (text 200 "hi")) (Pair "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\nConnection: close\r\n\r\n" (Pair (Pair "bytes" #x"6869") false)))
      (Cons (eq (see false get0 (text 200 "hi")) (Pair "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\nConnection: close\r\n\r\n" (Pair (Pair "bytes" #x"6869") false)))
      (Cons (eq (see false get0k (text 200 "hi")) (Pair "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\n" (Pair (Pair "bytes" #x"6869") true)))
      ; Chunks: chunked to HTTP/1.1, close-delimited to HTTP/1.0
      (Cons (eq (see false get1 (stream 200 "x/y" internal.ab)) (Pair "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n" (Pair (Pair "chunked" #x"6162") true)))
      (Cons (eq (see false get0k (stream 200 "x/y" internal.ab)) (Pair "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nConnection: close\r\n\r\n" (Pair (Pair "raw" #x"6162") false)))
      (Cons (eq (see false get0 chunks) (Pair "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nConnection: close\r\n\r\n" (Pair (Pair "raw" #x"") false)))
      ; HEAD keeps GET's framing header, sends no body, never calls the producer
      (Cons (eq (see false head1 (text 200 "hi")) (Pair "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\n\r\n" (Pair (Pair "none" #x"") true)))
      (Cons (eq (see false head1 (stream 200 "x/y" (fn () (panic "called")))) (Pair "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n" (Pair (Pair "none" #x"") true)))
      ; 204 and 304: no body, no framing
      (Cons (eq (see false get1 (text 204 "hi")) (Pair "HTTP/1.1 204 No Content\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n" (Pair (Pair "none" #x"") true)))
      (Cons (eq (see false get1 (with-header "ETag" "x" (status 304))) (Pair "HTTP/1.1 304 Not Modified\r\nETag: x\r\n\r\n" (Pair (Pair "none" #x"") true)))
      ; a 1xx from a handler is a plain 500 (interim responses are the server's own)
      (Cons (eq (see false get1 (status 101)) (Pair h500 (Pair b500 true)))
      (Cons (eq (see false get1 (stream 204 "x/y" (fn () (panic "called")))) (Pair "HTTP/1.1 204 No Content\r\nContent-Type: x/y\r\n\r\n" (Pair (Pair "none" #x"") true)))
      ; the handler's framing headers are dropped, in any case
      (Cons (eq (see false get1 (SrvResponse 200 (Cons (Pair "content-length" "9") (Cons (Pair "X" "1") (Cons (Pair "Transfer-Encoding" "gzip") (Cons (Pair "CONNECTION" "upgrade") (Nil))))) (BodyFull #x"61")))
                (Pair "HTTP/1.1 200 OK\r\nX: 1\r\nContent-Length: 1\r\n\r\n" (Pair (Pair "bytes" #x"61") true)))
      ; an invalid header or status is a plain 500
      (Cons (eq (see false get1 (SrvResponse 200 (Cons (Pair "X" "a\r\nY: 1") (Nil)) (BodyFull #x"61"))) (Pair h500 (Pair b500 true)))
      (Cons (eq (see false get1 (bytes 200 "a\nb" #x"61")) (Pair h500 (Pair b500 true)))
      (Cons (eq (see false get1 (status 99)) (Pair h500 (Pair b500 true)))
      (Cons (eq (see false get1 (status 600)) (Pair h500 (Pair b500 true)))
      (Cons (eq (see false head1 (status 600)) (Pair h500 (Pair (Pair "none" #x"") true)))
      (Cons (eq (see false get1 (status 299)) (Pair "HTTP/1.1 299 \r\nContent-Length: 0\r\n\r\n" (Pair (Pair "none" #x"") true)))
      (Cons (eq (see false get1 (status 100)) (Pair h500 (Pair b500 true)))
      ; a refused response is planned as the 500, which keeps the connection open: the handler's Connection: close goes with it
      (Cons (eq (see false get1 (SrvResponse 200 (Cons (Pair "Connection" "close") (Cons (Pair "X" "\n") (Nil))) (BodyFull #x""))) (Pair h500 (Pair b500 true)))
      ; HEAD, 204 or 304 over HTTP/1.0 keep-alive on a Chunks body: no framing, no body, kept open
      (Cons (eq (see false (internal.req-v "HEAD" 0 internal.conn-keep) (stream 200 "x/y" (fn () (panic "called")))) (Pair "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nConnection: keep-alive\r\n\r\n" (Pair (Pair "none" #x"") true)))
      (Cons (eq (see false get0k (stream 204 "x/y" (fn () (panic "called")))) (Pair "HTTP/1.1 204 No Content\r\nContent-Type: x/y\r\nConnection: keep-alive\r\n\r\n" (Pair (Pair "none" #x"") true)))
      (Cons (eq (see false get0 (stream 304 "x/y" (fn () (panic "called")))) (Pair "HTTP/1.1 304 Not Modified\r\nContent-Type: x/y\r\nConnection: close\r\n\r\n" (Pair (Pair "none" #x"") false)))
      (Nil)))))))))))))))))))))))))))))))
; How the server writes resp to req (plan A12): a response internal.bad-response refuses (a 1xx
; among them) becomes (text 500 "Internal Server Error"); the handler's Content-Length,
; Transfer-Encoding and Connection headers are dropped; a Full body gets Content-Length, a Chunks
; body Transfer-Encoding: chunked for HTTP/1.1 and nothing for HTTP/1.0 (close-delimited); 204
; and 304 get no body and no framing header; HEAD keeps the framing header but sends no body
; (the producer is never called). The connection stays open as internal.keep? says, unless the
; body goes out close-delimited (decided after the body, so a 204, 304 or HEAD answer to an
; HTTP/1.0 keep-alive request with a Chunks body stays open); Connection: close when it closes,
; Connection: keep-alive when an HTTP/1.0 one stays open. No Date header.
(def internal.plan : (forall (e) (-> Bool ServerRequest (ServerResponse e) (! [exn] (internal.Plan e)))) (fn (stopping req resp0)
  (let ((resp (match (internal.bad-response resp0) ((None) resp0) ((Some _) (text 500 "Internal Server Error")))))
    (match resp ((SrvResponse c hs0 body)
      (let ((minor (req-version req))
            (head (eq (req-method req) "HEAD")))
        (let ((framed (if (if (eq c 204) true (eq c 304)) (Pair (Nil) (internal.SendNone))
                        (match body
                          ((BodyFull b) (Pair (Cons (Pair "Content-Length" (from-int (bytes-length b))) (Nil))
                                              (if (if head true (eq (bytes-length b) 0)) (internal.SendNone) (internal.SendBytes b))))
                          ((BodyChunks f) (if (eq minor 1)
                                            (Pair (Cons (Pair "Transfer-Encoding" "chunked") (Nil)) (if head (internal.SendNone) (internal.SendChunked f)))
                                            (Pair (Nil) (if head (internal.SendNone) (internal.SendRaw f)))))))))
          (match framed ((Pair fh send)
            (let ((keep (match send ((internal.SendRaw _) false) (_ (internal.keep? stopping req resp)))))
              (let ((conn (if keep (if (eq minor 0) (Cons (Pair "Connection" "keep-alive") (Nil)) (Nil)) (Cons (Pair "Connection" "close") (Nil)))))
                (internal.Plan (internal.encode-head c (append (internal.without internal.framing-names hs0) (append fh conn))) send keep))))))))))))

(spec internal.error-response : (forall (e) (-> Int String (! [] (ServerResponse e))))
  (prop examples (fn () (internal.resp-is (internal.error-response 400 "bad header") 400
    (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil)) (string->bytes "bad header")))))
; The server's own answer to a request it refuses (ReqBad's status and reason, or 408 "request
; timeout"): status c and why as the text body. The caller plans it as closing (internal.refuse,
; internal.answer), which adds Connection: close.
(def internal.error-response : (forall (e) (-> Int String (! [] (ServerResponse e)))) (fn (c why)
  (SrvResponse c (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil)) (BodyFull (string->bytes why)))))

; The request internal.refuse plans against: a GET over HTTP/1.1 (it has no request of its own).
(def internal.no-request : ServerRequest (SrvRequest "GET" "/" "" (Nil) (Nil) #x"" (Pair "" 0) 1 (Nil)))

; Sends producer f's pieces with io (plan A12, A17), on the connection's own task and outside
; request-timeout (the head has gone out): each call of f runs under catch-fault; an empty piece
; is skipped (an empty chunk would end the body); chunked, each piece goes out as a chunk (its
; size, internal.hex-size, then CRLF, the piece, CRLF) and None as the last chunk "0\r\n\r\n";
; raw (HTTP/1.0, close-delimited), each piece as it is and nothing at None (such a body ends
; only at the close: internal.send-body closes it). A fault in f is logged as (internal.abort-line
; method path code message), with req's method and path (the 200's head has gone out: the
; response is aborted, not a 500), and nothing more is written: false, so the connection closes
; without a last chunk and the client sees the body cut short (spec §4). True when the body went
; out whole (a failed write is false too).
(def internal.send-pieces : (forall (e) (-> (internal.Io e) ServerRequest Bool (-> Unit (! [div exn | e] (Option Bytes))) (! [div exn | e] Bool)))
  (fn (io req chunked f) (match io ((internal.Io _ write _ log _)
    (match (catch-fault f)
      ((Ok (Some b)) (if (eq (bytes-length b) 0) (internal.send-pieces io req chunked f)
        (if (write (if chunked (bytes-append (string->bytes (string-append (internal.hex-size (bytes-length b)) "\r\n")) (bytes-append b (string->bytes "\r\n"))) b))
          (internal.send-pieces io req chunked f)
          false)))
      ((Ok (None)) (if chunked (write (string->bytes "0\r\n\r\n")) true))
      ((Err (Pair c m)) (let ((u (log (internal.abort-line (req-method req) (req-path req) c m)))) false)))))))

; Writes a plan's body with io, answering req: nothing, Full bytes at once, or a Chunks
; producer's pieces (internal.send-pieces), chunked or raw; true when it all went out and the
; connection may stay open: false after a raw body, whole or not, which ends only at the close.
(def internal.send-body : (forall (e) (-> (internal.Io e) ServerRequest (internal.Send e) (! [div exn | e] Bool))) (fn (io req send)
  (match io ((internal.Io _ write _ _ _)
    (match send
      ((internal.SendNone) true)
      ((internal.SendBytes b) (write b))
      ((internal.SendChunked f) (internal.send-pieces io req true f))
      ((internal.SendRaw f) (let ((u (internal.send-pieces io req false f))) false)))))))

; Writes plan p for req with io; whether the connection stays open (false when a write failed or
; a producer faulted).
(def internal.write-plan : (forall (e) (-> (internal.Io e) ServerRequest (internal.Plan e) (! [div exn | e] Bool))) (fn (io req p)
  (match io ((internal.Io _ write _ _ _) (match p ((internal.Plan head send keep)
    (if (write head) (if (internal.send-body io req send) keep false) false)))))))

; Refuses the request on io with status c and reason why (internal.error-response), planned as
; closing (stopping true): a refusal ends the connection.
(def internal.refuse : (forall (e) (-> (internal.Io e) Int String (! [div exn | e] Unit))) (fn (io c why)
  (let ((u (internal.write-plan io internal.no-request (internal.plan true internal.no-request (internal.error-response c why))))) unit)))

; Answers req on io (plan A16, A17): runs app, recovered outermost with io's log (A26), under
; within the time left of request-timeout since the request's first byte at t0 (408 when it
; runs out, closing), marks the connection busy once app has answered (which says whether the
; server is stopping: a stop during the handler closes the connection after this answer, with
; Connection: close), logs a response the server cannot write as it is (internal.bad-response;
; it is sent as a 500), and writes its plan. Whether the connection stays open. The caller has
; marked the connection busy already (internal.request-loop, at ReqDone if not before; http-test
; has no stop to see).
(def internal.answer : (forall (e) (-> ServerOpts Int (internal.Io e) (-> ServerRequest (! [div exn | e] (ServerResponse e))) ServerRequest (! [div exn async | e] Bool)))
  (fn (opts t0 io app req) (match io ((internal.Io _ _ mark log _)
    (let ((left (- (internal.request-timeout opts) (- (now-ms unit) t0))))
      (match (match (within left (fn () ((internal.recover-with log app) req)))
               ((Some r) (Pair (mark false) r))
               ((None) (Pair true (internal.error-response 408 "request timeout"))))
        ((Pair closing resp)
          (let ((u (match (internal.bad-response resp)
                     ((Some why) (log (internal.fault-line (req-method req) (req-path req) "http.bad_response" why)))
                     ((None) unit))))
            (internal.write-plan io req (internal.plan closing req resp))))))))))

(spec internal.head-done? : (-> ReqParser (! [] Bool))
  (prop examples (fn () (let ((at (fn (s) (match (parse-request (string->bytes s) (request-parser 999 99)) ((ReqNeedMore p) (Some (internal.head-done? p))) ((ReqContinue p) (Some (internal.head-done? p))) (_ (None))))))
    (all (fn (x) (match x ((Pair s want) (eq (at s) want))))
      (Cons (Pair "GET / HTTP/1.1\r\nHo" (Some false))
      (Cons (Pair "\r\n" (Some false))
      (Cons (Pair "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\na" (Some true))
      (Cons (Pair "POST / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n" (Some true))
      (Cons (Pair "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n1\r\n" (Some true))
      (Nil)))))))))))
; Whether parser p has the whole head of its request (plan A14: from then on the request is in
; flight, and a stopping server lets it finish): it is reading the body.
(def internal.head-done? : (-> ReqParser (! [] Bool)) (fn (p)
  (match p ((ReqParser _ _ _ (internal.ReqBody _ _ _ _)) true) (_ false))))

; One request on io, from parser step st (plan A16): needs more, read (not idle; TimedOut is
; 408, Eof is fed as the empty chunk), the connection marked busy once, the first time the head
; is in (internal.head-done?: in flight, A14; busy says it is marked already, so a body read in
; many pieces marks it once); ReqContinue, write the interim 100, then as needs more (which
; marks it busy: a ReqContinue parser has the head); ReqDone, mark it busy unless busy says it
; is (a request without a body is in flight from the moment its head is in), answer, then
; (Some rest) when the connection stays open; ReqBad, refuse; ReqEof, None. A connection in the
; middle of a head stays idle, so a stop closes it.
(def internal.request-loop : (forall (e) (-> ServerOpts Int (internal.Io e) (-> ServerRequest (! [div exn | e] (ServerResponse e))) Bool ReqStep (! [div exn async | e] (Option Bytes))))
  (fn (opts t0 io app busy st) (match io ((internal.Io read write mark _ _)
    (match st
      ((ReqNeedMore p) (let ((now-busy (if busy true (if (internal.head-done? p) (let ((u (mark false))) true) false))))
        (match (read false)
          ((internal.Got b) (internal.request-loop opts t0 io app now-busy (parse-request b p)))
          ((internal.Eof) (internal.request-loop opts t0 io app now-busy (parse-request #x"" p)))
          ((internal.TimedOut) (let ((v (internal.refuse io 408 "request timeout"))) (None))))))
      ((ReqContinue p) (if (write (string->bytes "HTTP/1.1 100 Continue\r\n\r\n")) (internal.request-loop opts t0 io app busy (ReqNeedMore p)) (None)))
      ((ReqDone req rest) (let ((u (if busy unit (let ((v (mark false))) unit)))) (if (internal.answer opts t0 io app req) (Some rest) (None))))
      ((ReqBad c why) (let ((u (internal.refuse io c why))) (None)))
      ((ReqEof) (None)))))))

; Serves one connection on io (plan A16): marks it idle (returning if the server is stopping),
; then parses the next request from buf, or, when buf is empty, from a read in the idle phase
; (idle-timeout; Eof or TimedOut there closes quietly); the request's time starts at its first
; byte. Requests are answered one at a time, in order; the bytes after one (pipelined) start the
; next. A connection that closes once a request has begun (refused, answered with close, a
; failed write, a producer's fault, EOF within a request) lingers (io's linger) first: the
; client may have sent more than was read (a body over max-body, pipelined requests).
(def internal.serve-conn : (forall (e) (-> ServerOpts (internal.Io e) (-> ServerRequest (! [div exn | e] (ServerResponse e))) Bytes (! [div exn async | e] Unit)))
  (fn (opts io app buf) (match io ((internal.Io read _ mark _ linger)
    (if (mark true) unit
      (let ((p (request-parser (internal.max-head opts) (internal.max-body opts))))
        (match (if (eq (bytes-length buf) 0) (read true) (internal.Got buf))
          ((internal.Got b) (match (internal.request-loop opts (now-ms unit) io app false (parse-request b p))
            ((Some rest) (internal.serve-conn opts io app rest))
            ((None) (linger unit))))
          (_ unit))))))))

; ---------------------------------------------------------------- the server

; The connections' shared state (plan A14): stopping, the next connection id, the idle
; connections' streams by id (A32: a connection parked in a read between requests, or in the
; middle of a head), and the accept task once server-run has started it.
(data internal.ConnState (internal.ConnState Bool Int (List (Pair Int Stream)) (Option (Task (Result Unit NetError)))))

; A server (plan A14): opts, app, listener, state, slots (a Chan of capacity max-connections:
; one unit per open connection) and done (closed when server-run ends).
(data (Server e) (opaque) (HttpServer ServerOpts (-> ServerRequest (! [div exn | e] (ServerResponse e))) Listener (Mutex internal.ConnState) (Chan Unit) (Chan Unit)))

; (http-serve opts app l): a server for app on l, serving nothing until server-run runs it. Its
; row has io: it is an io shell (it takes a socket), so it needs no spec.
(def http-serve : (forall (e) (-> ServerOpts (-> ServerRequest (! [div exn | e] (ServerResponse e))) Listener (! [io exn async] (Server e)))) (fn (opts app l)
  (HttpServer opts app l (mutex (internal.ConnState false 0 (Nil) (None))) (chan (max 1 (internal.max-connections opts))) (chan 1))))

; (server-addr srv): the host and port srv listens on (listener-addr).
(def server-addr : (forall (e) (-> (Server e) (! [io] (Pair String Int)))) (fn (srv)
  (match srv ((HttpServer _ _ l _ _ _) (listener-addr l)))))

; req with peer as its client's address.
(def internal.with-peer : (-> (Pair String Int) ServerRequest (! [] ServerRequest)) (fn (peer req)
  (match req ((SrvRequest m p q qs hs b _ v ps) (SrvRequest m p q qs hs b peer v ps)))))

; The state with connection id's stream s idle (when idle and not stopping) or not.
(def internal.set-idle : (-> Int Stream Bool internal.ConnState (! [] internal.ConnState)) (fn (id s idle cs)
  (match cs ((internal.ConnState stop n xs t)
    (let ((others (filter (fn (p) (match p ((Pair j _) (not (eq j id))))) xs)))
      (internal.ConnState stop n (if (if idle (not stop) false) (Cons (Pair id s) others) others) t))))))

; Shuts s's write side (the peer reads EOF after what was written; reads go on): tcp-shutdown
; for a plain stream; true when it did. A TLS stream is not half-closed here (false, nothing
; done): the server accepts plain HTTP only (plan A32), and std.net has no TLS shutdown short of
; tls-close. False too when tcp-shutdown fails (the peer is gone, say).
(def internal.stream-shutdown : (-> Stream (! [io exn] Bool)) (fn (s) (match s
  ((NetPlain c) (match (tcp-shutdown c) ((Ok _) true) ((Err _) false)))
  ((NetTls _) false))))

; Reads and drops what s still gives, until EOF, an error, no byte before the time until (now-ms)
; or left bytes read (a lingering close's drain).
(def internal.drain : (-> Stream Int Int (! [io exn async div] Unit)) (fn (s until left)
  (let ((ms (- until (now-ms unit))))
    (if (if (<= left 0) true (<= ms 0)) unit
      (match (timeout ms (fn () (stream-read 65536 s)))
        ((Some (Ok b)) (if (eq (bytes-length b) 0) unit (internal.drain s until (- left (bytes-length b)))))
        (_ unit))))))

; How long and how much a lingering close drains (internal.sock-io's linger): 500 ms, 256 KiB.
(def internal.linger-ms : Int 500)
(def internal.linger-bytes : Int 262144)

; The socket shell's internal.Io for connection id on stream s (plan A16, A17, A32): read is
; (stream-read 65536 s) under timeout: idle-timeout between requests, else what is left of
; request-timeout since the request's first byte (kept in a Mutex: the first byte of an idle
; read, or the idle mark for a request already buffered); an empty read or an error is Eof, no
; byte in time TimedOut. write is stream-write (false on an error). mark records the
; connection as idle or busy in st and gives the stopping flag. log is eprintln. linger is a
; lingering close's first half (RFC 9112 §9.6): shut the write side (internal.stream-shutdown),
; so the client reads the response and then EOF, and drain what it still sends
; (internal.drain, for at most internal.linger-ms and internal.linger-bytes), so the close that
; follows (internal.conn-task) finds nothing unread and sends no reset that could destroy the
; response in the client's buffers. The drain runs only after a real shutdown (a TLS stream, or
; a shutdown that failed, closes at once: without the EOF the client would not stop sending)
; and not when the server is stopping (mark's flag; server-stop's grace is not spent lingering).
(def internal.sock-io : (forall (e) (-> ServerOpts (Mutex internal.ConnState) Int Stream (! [async] (internal.Io [io async | e])))) (fn (opts st id s)
  (let ((first (mutex 0)))
    (let ((stamp (the (-> Unit (! [div exn io async | e] Unit)) (fn () (let ((now (now-ms unit))) (with-mutex (fn (t) (Pair now unit)) first))))))
     (let ((mark (the (-> Bool (! [div exn io async | e] Bool)) (fn (idle)
            (let ((u (if idle (stamp unit) unit)))
              (with-mutex (fn (cs) (match cs ((internal.ConnState stop _ _ _) (Pair (internal.set-idle id s idle cs) stop)))) st))))))
      (internal.Io
        (the (-> Bool (! [div exn io async | e] internal.Read)) (fn (idle)
          (let ((ms (if idle (internal.idle-timeout opts)
                      (- (internal.request-timeout opts) (- (now-ms unit) (with-mutex (fn (t) (Pair t t)) first))))))
            (match (timeout ms (fn () (stream-read 65536 s)))
              ((Some (Ok b)) (if (eq (bytes-length b) 0) (internal.Eof) (let ((u (if idle (stamp unit) unit))) (internal.Got b))))
              ((Some (Err _)) (internal.Eof))
              ((None) (internal.TimedOut))))))
        (the (-> Bytes (! [div exn io async | e] Bool)) (fn (b) (match (stream-write b s) ((Ok _) true) ((Err _) false))))
        mark
        (the (-> String (! [div exn io async | e] Unit)) (fn (line) (eprintln line)))
        (the (-> Unit (! [div exn io async | e] Unit)) (fn ()
          (if (internal.stream-shutdown s)
            (if (mark false) unit (internal.drain s (+ (now-ms unit) internal.linger-ms) internal.linger-bytes))
            unit)))))))))

; Logs line to stderr, as far as it can: a fault in eprintln itself is dropped.
(def internal.log-quietly : (-> String (! [io] Unit)) (fn (line)
  (match (catch-fault (fn () (eprintln line))) (_ unit))))

; One connection's task: serve it (the peer from conn-addrs in every request), then forget it,
; close it and free its slot. Every step runs under catch-fault, so no fault of one connection
; ends the server (plan A14 has the accept task's scope end on one): a fault is logged as
; "connection fault: CODE: MESSAGE" and the cleanup still runs. The cleanup is best-effort: a
; cancelled task (server-stop past its grace) stops where it is, and its stream closes when it
; is dropped; server-stop closes the idle streams it takes from the state itself.
(def internal.conn-task : (forall (e) (-> ServerOpts (-> ServerRequest (! [div exn | e] (ServerResponse e))) (Mutex internal.ConnState) (Chan Unit) Int Conn (! [io exn async div | e] Unit)))
  (fn (opts app st slots id c)
    (let ((s (NetPlain c)))
      (let ((r (catch-fault (the (-> Unit (! [io exn async div | e] Unit)) (fn ()
                 (let ((peer (match (conn-addrs c) ((Pair _ remote) remote))))
                   (internal.serve-conn opts (the (internal.Io [io async | e]) (internal.sock-io opts st id s))
                     (fn (req) (internal.with-io (internal.with-async (app (internal.with-peer peer req))))) #x"")))))))
        (let ((u (match r ((Ok _) unit) ((Err (Pair code m)) (internal.log-quietly (string-append "connection fault: " (string-append code (string-append ": " (internal.escape-controls m)))))))))
          (let ((v (catch-fault (fn () (with-mutex (fn (cs) (Pair (internal.set-idle id s false cs) unit)) st))))
                (w (stream-close s)))
            (match (catch-fault (fn () (recv slots))) (_ unit))))))))

(spec internal.backoff : (-> Int (! [] Int))
  (prop examples (fn () (all (fn (p) (match p ((Pair d n) (eq (internal.backoff d) n))))
    (Cons (Pair 0 10) (Cons (Pair -5 10) (Cons (Pair 1 2) (Cons (Pair 10 20) (Cons (Pair 20 40) (Cons (Pair 320 640) (Cons (Pair 499 998)
    (Cons (Pair 500 1000) (Cons (Pair 501 1000) (Cons (Pair 640 1000) (Cons (Pair 1000 1000) (Nil)))))))))))))))
  ; The pauses from a success on: 10, 20, 40, ... 640, then 1000 for good.
  (prop from-a-success (fn () (eq (reverse (fold (fn (ps i) (match ps ((Cons p _) (Cons (internal.backoff p) ps)) ((Nil) ps))) (Cons 0 (Nil)) (range 0 9)))
    (Cons 0 (Cons 10 (Cons 20 (Cons 40 (Cons 80 (Cons 160 (Cons 320 (Cons 640 (Cons 1000 (Cons 1000 (Nil)))))))))))))))
; The pause in ms after an accept error, given the last pause d, a pause this gave or 0 after a
; successful accept: 10 ms first, then twice the last, at most 1 s (internal.accept-loop).
(def internal.backoff : (-> Int (! [] Int)) (fn (d) (if (<= d 0) 10 (min 1000 (* 2 d)))))

; Accepts on l until it is closed (plan A14), each connection a task in scope sc: a unit sent to
; slots first, so accept waits while max-connections are open. Unlike A14, another accept error
; or fault (eval.too_many_sockets, say) does not end the loop: the slot is given back and the loop
; accepts again after a pause, pause ms after the last error (0 after a success), backing off
; (internal.backoff: 10 ms, doubling, at most 1 s) while the errors last, so a persistent one
; does not spin. An error is logged ("accept: ...") only when its text differs from the last
; one logged since the last success (last), so a persistent error is logged once, not 100 times
; a second.
(def internal.accept-loop : (forall (e) (-> Scope ServerOpts (-> ServerRequest (! [div exn | e] (ServerResponse e))) Listener (Mutex internal.ConnState) (Chan Unit) Int (Option String) (! [io exn async div | e] (Result Unit NetError))))
  (fn (sc opts app l st slots pause last)
    (let ((u (send unit slots))
          (again (the (-> String (! [io exn async div | e] (Result Unit NetError))) (fn (why)
                   (let ((v (if (eq (Some why) last) unit (internal.log-quietly (string-append "accept: " (internal.escape-controls why)))))
                         (next (internal.backoff pause)))
                     (let ((w (recv slots)) (x (sleep next)))
                       (internal.accept-loop sc opts app l st slots next (Some why))))))))
      (match (catch-fault (fn () (tcp-accept l)))
        ((Ok (Err (Closed))) (Ok unit))
        ((Ok (Err e)) (again (show e)))
        ((Err (Pair code m)) (again (string-append code (string-append ": " m))))
        ((Ok (Ok c)) (let ((id (with-mutex (fn (cs) (match cs ((internal.ConnState stop n xs t) (Pair (internal.ConnState stop (+ n 1) xs t) n)))) st)))
          (let ((t (spawn (the (-> Unit (! [io exn async div | e] Unit)) (fn () (internal.conn-task opts app st slots id c))) sc)))
            (internal.accept-loop sc opts app l st slots 0 (None)))))))))

; (server-run srv): serves srv's listener until it is closed (plan A14): one accept task, recorded
; in the state (None there until server-run has spawned it: a server-stop before then finds no
; task to wait for or cancel, and closing the listener ends the accept loop as soon as it
; starts), holding a scope of connection tasks; (Ok unit) once the listener is closed and every
; connection has ended. done is closed when it ends, whatever the end: the accept task
; cancelled (by server-stop past its grace) is (Ok unit) too, and another fault is raised again
; after done is closed (as eval.panic, "CODE: MESSAGE"). Only server-run's own cancellation
; skips closing done.
(def server-run : (forall (e) (-> (Server e) (! [io exn async div | e] (Result Unit NetError)))) (fn (srv)
  (match srv ((HttpServer opts app l st slots done)
    (let ((r (catch-fault (the (-> Unit (! [io exn async div | e] (Result Unit NetError))) (fn ()
               (scope (fn (sc)
                 (let ((t (spawn (the (-> Unit (! [io exn async div | e] (Result Unit NetError))) (fn () (scope (fn (inner) (internal.accept-loop inner opts app l st slots 0 (None)))))) sc)))
                   (let ((u (with-mutex (fn (cs) (match cs ((internal.ConnState stop n xs _) (Pair (internal.ConnState stop n xs (Some t)) unit)))) st)))
                     (await t))))))))))
      (let ((u (close done)))
        (match r
          ((Ok x) x)
          ((Err (Pair code m)) (if (eq code "task.cancelled") (Ok unit) (panic (string-append code (string-append ": " m))))))))))))

; (server-stop grace srv) (plan A14, investigation b): closes the listener (the parked accept
; gives Closed), marks the server stopping and takes the idle connections and the accept task
; from the state, closes each idle stream (its parked read ends), then waits up to grace ms for
; server-run to end (done closed): true if it did; else cancels the accept task (and with it
; the connection tasks in its scope), waits up to grace ms more for done (bounded: a server-run
; that was itself cancelled never closes it) and gives false. No accept task yet (server-run has
; not started, or has spawned its accept task but not yet recorded it: a stop in that window
; finds None, which is fine, as the accept task then finds the listener closed): true at once,
; and a server-run after it ends at once. Once done is closed, a stop gives true at once.
(def server-stop : (forall (e) (-> Int (Server e) (! [io exn async div] Bool))) (fn (grace srv)
  (match srv ((HttpServer _ _ l st _ done)
    (let ((u (listener-close l)))
      (match (with-mutex (fn (cs) (match cs ((internal.ConnState _ n xs t) (Pair (internal.ConnState true n (Nil) t) (Pair xs t))))) st)
        ((Pair idle task)
          (let ((v (fold (fn (w p) (match p ((Pair _ s) (stream-close s)))) unit idle)))
            (match task
              ((None) true)
              ((Some t) (match (timeout grace (fn () (recv done)))
                ((Some _) true)
                ((None) (let ((x (cancel t))) (let ((y (timeout grace (fn () (recv done))))) false))))))))))))))

; ---------------------------------------------------------------- testing without sockets

; r with its row widened by st, as internal.with-io (http-test's Io writes to a Ref). with-st,
; with-io and with-async are copies because a row label can't be abstracted over.
(def internal.with-st : (forall (e) (-> (ServerResponse e) (! [] (ServerResponse [st | e])))) (fn (r)
  (match r ((SrvResponse c hs body) (SrvResponse c hs (match body
    ((BodyFull b) (BodyFull b))
    ((BodyChunks f) (BodyChunks (the (-> Unit (! [div exn st | e] (Option Bytes))) (fn () (f unit)))))))))))

; app with its row widened by st (internal.with-st on each response): the app http-test and
; http-test-raw run.
(def internal.st-app : (forall (e) (-> (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [] (-> ServerRequest (! [div exn st | e] (ServerResponse [st | e])))))) (fn (app)
  (fn (req) (internal.with-st (app req)))))

; The internal.Io http-test and http-test-raw run the core on (plan A16): no input (a read is
; Eof), each write appended to out (never failing), never stopping, a silent log, no linger.
(def internal.ref-io : (forall (e) (-> (Ref Bytes) (! [] (internal.Io [st | e])))) (fn (out)
  (internal.Io
    (the (-> Bool (! [div exn st | e] internal.Read)) (fn (idle) (internal.Eof)))
    (the (-> Bytes (! [div exn st | e] Bool)) (fn (b) (let ((u (ref-set! (bytes-append (ref-get out) b) out))) true)))
    (the (-> Bool (! [div exn st | e] Bool)) (fn (idle) false))
    (the (-> String (! [div exn st | e] Unit)) (fn (line) unit))
    (the (-> Unit (! [div exn st | e] Unit)) (fn () unit)))))

(spec http-test : (forall (e) (-> ServerRequest (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [st div exn async | e] Bytes)))
  (prop echo (fn (w) (let ((p (string-append "/" (internal.word w))))
    (eq (http-test (internal.get p) internal.echo) (internal.expect-text 200 p false)))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (http-test (internal.get "/a") internal.boom) (internal.expect-text 500 "Internal Server Error" false))
    (Cons (eq (http-test (internal.get "/a") (fn (req) (status 99))) (internal.expect-text 500 "Internal Server Error" false))
    (Cons (eq (http-test (make-request "HEAD" "/ab" (Nil) #x"") internal.echo)
              (string->bytes "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 3\r\n\r\n"))
    (Cons (eq (http-test (make-request "GET" "/a" internal.conn-close #x"") internal.echo) (internal.expect-text 200 "/a" true))
    (Cons (eq (http-test (internal.get "/") (fn (req) (stream 200 "x/y" (fn () (None)))))
              (string->bytes "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"))
    (Cons (eq (http-test (internal.get "/") (fn (req) (status 204))) (string->bytes "HTTP/1.1 204 No Content\r\n\r\n"))
    (Nil)))))))))))
; (http-test req app): the bytes the server writes answering req with app on a kept-alive
; HTTP/1.1 connection: app recovered outermost (a fault is a 500), the response planned and
; written as the server writes it (internal.answer under server-defaults, with a silent log).
; No socket: the connection is in memory (internal.ref-io).
(def http-test : (forall (e) (-> ServerRequest (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [st div exn async | e] Bytes))) (fn (req app)
  (let ((out (ref #x"")))
    (let ((u (internal.answer server-defaults (now-ms unit) (internal.ref-io out) (internal.st-app app) req)))
      (ref-get out)))))

(spec http-test-raw : (forall (e) (-> Bytes (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [st div exn async | e] Bytes)))
  ; Expect: 100-continue with body bytes in the same read as the head: no 100 Continue.
  (prop continue-with-body (fn (w) (let ((b (internal.word w)))
    (eq (http-test-raw (string->bytes (string-append "POST /a HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: "
                         (string-append (from-int (string-length b)) (string-append "\r\n\r\n" b)))) internal.body-length)
        (internal.expect-text 200 (from-int (string-length b)) false)))))
  (prop examples (fn () (all (fn (x) x)
    (Cons (eq (http-test-raw (string->bytes "POST /a HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n") internal.body-length)
              (bytes-append (string->bytes "HTTP/1.1 100 Continue\r\n\r\n") (internal.expect-error 400 "connection closed early")))
    (Cons (eq (http-test-raw #x"" internal.echo) #x"")
    (Cons (eq (http-test-raw (string->bytes "GET /a HTTP/1.1\r\nHo") internal.echo) (internal.expect-error 400 "connection closed early"))
    (Cons (eq (http-test-raw (string->bytes "G") internal.echo) (internal.expect-error 400 "connection closed early"))
    (Cons (eq (http-test-raw (string->bytes "GET /a HTTP/1.0\r\n\r\nGET /b HTTP/1.0\r\n\r\n") internal.echo) (internal.expect-text 200 "/a" true))
    (Cons (eq (http-test-raw (string->bytes "GET / HTTP/1.1\r\n\r\n") internal.echo) (internal.expect-error 400 "missing or repeated host"))
    (Cons (eq (http-test-raw (internal.one-request "/a") internal.boom) (internal.expect-text 500 "Internal Server Error" false))
    (Nil))))))))))))
; (http-test-raw input app): every byte the server writes serving app on one connection whose
; client sends input at once and then closes its side: the responses to the requests in input,
; pipelined, answered in order, until the connection would close (internal.serve-conn under
; server-defaults, with a silent log). No socket: the connection is in memory (internal.ref-io).
(def http-test-raw : (forall (e) (-> Bytes (-> ServerRequest (! [div exn | e] (ServerResponse e))) (! [st div exn async | e] Bytes))) (fn (input app)
  (let ((out (ref #x"")))
    (let ((u (internal.serve-conn server-defaults (internal.ref-io out) (internal.st-app app) input)))
      (ref-get out)))))

; ---------------------------------------------------------------- request parser properties

; Test-only: the methods a generated request may have.
(def internal.methods (Cons "GET" (Cons "POST" (Cons "PUT" (Cons "DELETE" (Cons "PATCH" (Cons "HEAD" (Cons "OPTIONS" (Nil)))))))))
(def internal.method-of (fn (n) (unwrap-or "GET" (nth (internal.below n 7) internal.methods))))
; Test-only: generated headers as internal.sample-response makes them (X- names, values between
; < and >, at most 4).
(def internal.sample-headers (fn (hs) (match (internal.sample-response 0 "" hs #x"") ((HttpResponse _ _ h _) h))))

; Test-only: a request from generated values: method from internal.methods by n, path segments
; through http.internal.as-path, query through internal.as-query, at most 4 X- headers (as
; internal.sample-response), body.
(def internal.sample-request (fn (body hs q ps n)
  (HttpRequest (internal.method-of n) (HttpUrl "h" 80 (internal.as-path ps) (internal.as-query q)) (internal.sample-headers hs) body)))

; Test-only: the step after feeding chunks (as internal.feed, for ReqStep; ReqContinue keeps
; feeding), then EOF when it still needs more.
(def internal.feed-req (fn (pr chunks p) (match (fold (fn (s c) (match s
    ((ReqNeedMore q) (pr c q))
    ((ReqContinue q) (pr c q))
    ((ReqDone r rest) (ReqDone r (bytes-append rest c)))
    (_ s)))
  (ReqNeedMore p) chunks)
  ((ReqNeedMore q) (pr #x"" q))
  ((ReqContinue q) (pr #x"" q))
  (s s))))
; Test-only: the first step after the chunks that is not ReqNeedMore (no EOF).
(def internal.feed-until (fn (pr chunks p) (fold (fn (s c) (match s ((ReqNeedMore q) (pr c q)) (_ s))) (ReqNeedMore p) chunks)))

; A generated request printed by print-request and parsed back, whole and cut into pieces, with
; extra bytes after it: the method, path, query, headers (Host, the given ones, Content-Length
; when print-request adds it, Connection) and body come back, and the extra bytes are the rest.
(def internal.requests-agree (fn (pr n ps q hs body extra cuts)
  (match (internal.sample-request body hs q ps n) ((HttpRequest m u hs2 b)
    (internal.parts u (fn (_ _ _ path qq)
      (let ((k (bytes-length b))
            (whole (bytes-append (print-request (HttpRequest m u hs2 b)) extra)))
        (let ((want-hs (append (Cons (Pair "Host" "h") hs2)
                         (append (if (if (> k 0) true (internal.body-method? m)) (internal.cl (from-int k)) (Nil))
                                 (Cons (Pair "Connection" "keep-alive") (Nil)))))
              (p (request-parser 1000000 1000000)))
          (let ((want (ReqDone (SrvRequest m path qq (internal.query-pairs qq) want-hs b (Pair "" 0) 1 (Nil)) extra)))
            (if (eq (internal.feed-req pr (Cons whole (Nil)) p) want)
                (eq (internal.feed-req pr (internal.cut-into whole cuts) p) want)
                false))))))))))

; A generated chunked request (lines ending in \n alone when lf, chunk extensions when not,
; generated trailers) parsed back, whole and cut into pieces: the body is dechunked and the
; trailers dropped.
(def internal.chunked-requests-agree (fn (pr n hs body cuts trailers lf)
  (let ((eol (if lf "\n" "\r\n")) (m (internal.method-of n))
        (all-hs (append (Cons (Pair "Host" "h") (internal.sample-headers hs)) internal.chunked)))
    (let ((whole (bytes-append (string->bytes (string-append (join eol (Cons (string-append m " /c?a=%41 HTTP/1.1")
                                                                         (map (fn (x) (match x ((Pair k v) (string-append k (string-append ": " v))))) all-hs)))
                                                             (string-append eol eol)))
                               (internal.chunk body cuts (internal.sample-headers trailers) lf (not lf))))
          (want (ReqDone (SrvRequest m "/c" "a=%41" (Cons (Pair "a" "A") (Nil)) all-hs body (Pair "" 0) 1 (Nil)) #x""))
          (p (request-parser 1000000 1000000)))
      (if (eq (internal.feed-req pr (Cons whole (Nil)) p) want)
          (eq (internal.feed-req pr (internal.cut-into whole cuts) p) want)
          false)))))

; Test-only: whether the input s gives want under (request-parser mh mb), fed whole, and when
; split also fed in pieces of 1 and 2 bytes (then EOF if it still needs more).
(def internal.req-parses (fn (pr split mh mb s want) (let ((p (request-parser mh mb)) (b (string->bytes s)))
  (if (eq (internal.feed-req pr (Cons b (Nil)) p) want)
      (if split (eq (internal.feed-req pr (internal.small-pieces b) p) want) true)
      false))))
; Test-only: the request ReqDone gives for these fields (query pairs from q, no peer, no params).
(def internal.srv (fn (m path q hs body minor) (SrvRequest m path q (internal.query-pairs q) hs body (Pair "" 0) minor (Nil))))
(def internal.host-h (Cons (Pair "Host" "h") (Nil)))
(def internal.get-h (fn (path q) (ReqDone (internal.srv "GET" path q internal.host-h #x"" 1) #x"")))

; Test-only: request lines and targets. Each is true when the input gives what it should.
(def internal.req-line-examples (fn (pr split) (let ((ok (fn (s want) (internal.req-parses pr split 999 99 s want))) (hh "\r\nHost: h\r\n\r\n"))
  (Cons (ok (string-append "GET / HTTP/1.1" hh) (internal.get-h "/" ""))
  (Cons (ok (string-append "OPTIONS * HTTP/1.1" hh) (ReqDone (internal.srv "OPTIONS" "*" "" internal.host-h #x"" 1) #x""))
  (Cons (ok (string-append "GET http://x:8/a?b HTTP/1.1" hh) (ReqDone (internal.srv "GET" "/a" "b" (Cons (Pair "Host" "x:8") (Nil)) #x"" 1) #x""))
  (Cons (ok (string-append "GET https://x/a HTTP/1.1" hh) (ReqDone (internal.srv "GET" "/a" "" (Cons (Pair "Host" "x") (Nil)) #x"" 1) #x""))
  (Cons (ok (string-append "GET /a#b HTTP/1.1" hh) (ReqBad 400 "bad request target"))
  (Cons (ok (string-append "GET * HTTP/1.1" hh) (ReqBad 400 "bad request target"))
  (Cons (ok (string-append "GET ftp://x/ HTTP/1.1" hh) (ReqBad 400 "bad request target"))
  (Cons (ok (string-append "G@T / HTTP/1.1" hh) (ReqBad 400 "bad request line"))
  (Cons (ok (string-append "GET  / HTTP/1.1" hh) (ReqBad 400 "bad request line"))
  (Cons (ok (string-append "GET / HTTP/2.0" hh) (ReqBad 505 "http version not supported"))
  (Cons (ok (string-append "GET / HTTP/1.9" hh) (internal.get-h "/" ""))
  (Cons (ok (string-append "GET / http/1.1" hh) (ReqBad 400 "bad request line"))
  (Cons (ok (string-append "GET /a b HTTP/1.1" hh) (ReqBad 400 "bad request line"))
  (Cons (ok "DELETE /x?y HTTP/1.0\r\n\r\n" (ReqDone (internal.srv "DELETE" "/x" "y" (Nil) #x"" 0) #x""))
  (Cons (ok "\r\nGET / HTTP/1.1\r\nHost: h\r\n\r\n" (internal.get-h "/" ""))
  (Cons (ok "\n\r\n\nGET / HTTP/1.1\r\nHost: h\r\n\r\n" (internal.get-h "/" ""))
  (Nil))))))))))))))))))))

; Test-only: the Host rules.
(def internal.req-host-examples (fn (pr split) (let ((ok (fn (s want) (internal.req-parses pr split 999 99 s want))))
  (Cons (ok "GET / HTTP/1.1\r\n\r\n" (ReqBad 400 "missing or repeated host"))
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nhost: h\r\n\r\n" (ReqBad 400 "missing or repeated host"))
  (Cons (ok "GET / HTTP/1.1\r\nHost-X: h\r\n\r\n" (ReqBad 400 "missing or repeated host"))
  (Cons (ok "GET / HTTP/1.0\r\n\r\n" (ReqDone (internal.srv "GET" "/" "" (Nil) #x"" 0) #x""))
  (Cons (ok "GET / HTTP/1.0\r\nHost: a\r\nHOST: b\r\n\r\n" (ReqBad 400 "missing or repeated host"))
  (Cons (ok "GET / HTTP/1.0\r\nhost: a\r\n\r\n" (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "host" "a") (Nil)) #x"" 0) #x""))
  (Cons (ok "GET / HTTP/1.1\r\nX: 1\r\nHOST: h\r\n\r\n" (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "X" "1") (Cons (Pair "HOST" "h") (Nil))) #x"" 1) #x""))
  (Cons (ok "GET / HTTP/1.1\r\nHost: a, b\r\n\r\n" (ReqBad 400 "missing or repeated host"))
  (Cons (ok "GET http://x:8/a HTTP/1.1\r\nHost: other\r\n\r\n" (ReqDone (internal.srv "GET" "/a" "" (Cons (Pair "Host" "x:8") (Nil)) #x"" 1) #x""))
  (Cons (ok "GET http://x/a HTTP/1.1\r\nX: 1\r\nhost: other\r\nY: 2\r\n\r\n"
            (ReqDone (internal.srv "GET" "/a" "" (Cons (Pair "X" "1") (Cons (Pair "host" "x") (Cons (Pair "Y" "2") (Nil)))) #x"" 1) #x""))
  (Cons (ok "GET /a HTTP/1.1\r\nHost: other\r\n\r\n" (ReqDone (internal.srv "GET" "/a" "" (Cons (Pair "Host" "other") (Nil)) #x"" 1) #x""))
  (Cons (ok "GET http://[::1]:8/ HTTP/1.1\r\nHost: other\r\n\r\n" (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "Host" "[::1]:8") (Nil)) #x"" 1) #x""))
  (Cons (ok "GET http://x/ HTTP/1.1\r\n\r\n" (ReqBad 400 "missing or repeated host"))
  (Cons (ok "GET http://x/ HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n" (ReqBad 400 "missing or repeated host"))
  (Cons (ok "GET http://x:81/ HTTP/1.0\r\nX: 1\r\n\r\n" (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "X" "1") (Cons (Pair "Host" "x:81") (Nil))) #x"" 0) #x""))
  (Cons (ok "GET http://x/ HTTP/1.0\r\nhost: other\r\n\r\n" (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "host" "x") (Nil)) #x"" 0) #x""))
  (Cons (ok "GET http://x/ HTTP/1.1\r\nHost:\r\n\r\n" (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "Host" "x") (Nil)) #x"" 1) #x""))
  (Nil)))))))))))))))))))))

; Test-only: body framing (max-body 9).
(def internal.req-framing-examples (fn (pr split) (let ((ok (fn (s want) (internal.req-parses pr split 999 9 s want)))
                                                    (post (fn (s) (string-append "POST / HTTP/1.1\r\nHost: h\r\n" s)))
                                                    (posted (fn (hs body rest) (ReqDone (internal.srv "POST" "/" "" (Cons (Pair "Host" "h") hs) body 1) rest)))
                                                    (te internal.chunked))
  (Cons (ok (post "Content-Length: 3\r\n\r\nabcde") (posted (internal.cl "3") #x"616263" #x"6465"))
  (Cons (ok (post "Content-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n") (ReqBad 400 "bad framing"))
  (Cons (ok (post "Transfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\n") (ReqBad 400 "bad framing"))
  (Cons (ok (post "Content-Length: 2\r\ncontent-length: 2\r\n\r\nab") (posted (Cons (Pair "Content-Length" "2") (Cons (Pair "content-length" "2") (Nil))) #x"6162" #x""))
  (Cons (ok (post "Content-Length: 1\r\nContent-Length: 2\r\n\r\nab") (ReqBad 400 "bad framing"))
  (Cons (ok (post "Content-Length: x\r\n\r\n") (ReqBad 400 "bad framing"))
  (Cons (ok (post "Content-Length: 99999999999999999999\r\n\r\n") (ReqBad 413 "body too large"))
  (Cons (ok (post "Transfer-Encoding: gzip\r\n\r\n") (ReqBad 501 "unsupported transfer-encoding"))
  (Cons (ok "POST / HTTP/1.0\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n" (ReqBad 400 "bad framing"))
  (Cons (ok "POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\nContent-Length: 1\r\n\r\na" (ReqBad 400 "bad framing"))
  (Cons (ok "POST / HTTP/1.0\r\nTransfer-Encoding: gzip\r\n\r\n" (ReqBad 400 "bad framing"))
  (Cons (ok "POST / HTTP/1.0\r\ntransfer-encoding:\r\n\r\n" (ReqBad 400 "bad framing"))
  (Cons (ok "POST / HTTP/1.0\r\nContent-Length: 1\r\n\r\na" (ReqDone (internal.srv "POST" "/" "" (internal.cl "1") #x"61" 0) #x""))
  (Cons (ok (post "Transfer-Encoding: gzip, chunked\r\n\r\n1\r\na\r\n0\r\nT: 1\r\n\r\nz")
            (posted (Cons (Pair "Transfer-Encoding" "gzip, chunked") (Nil)) #x"61" #x"7a"))
  (Cons (ok (post "Transfer-Encoding: chunked\r\n\r\n2;x=y\r\nab\r\n1\r\nc\r\n0\r\n\r\n") (posted te #x"616263" #x""))
  (Cons (ok (post "Transfer-Encoding: chunked\r\n\r\nzz\r\n") (ReqBad 400 "bad chunk size"))
  (Cons (ok (post "Transfer-Encoding: chunked\r\n\r\n1\r\naX") (ReqBad 400 "bad chunk"))
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\n\r\nxyz" (ReqDone (internal.srv "GET" "/" "" internal.host-h #x"" 1) #x"78797a"))
  (Nil))))))))))))))))))))))

; Test-only: the limits, with (request-parser 64 10): a head of 64 bytes passes and 65 is 431;
; a body over 10 bytes is 413; a chunk-size line or trailers over 64 bytes are 400.
(def internal.req-limit-examples (fn (pr split) (let ((ok (fn (s want) (internal.req-parses pr split 64 10 s want)))
                                                  (pad (fn (k) (repeat k "a")))
                                                  (chunked (fn (s) (string-append "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n" s)))
                                                  (posted (fn (body) (ReqDone (internal.srv "POST" "/" "" (append internal.host-h internal.chunked) body 1) #x""))))
  (Cons (ok (string-append "GET / HTTP/1.1\r\nHost: h\r\nX: " (string-append (pad 32) "\r\n\r\n"))
            (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "Host" "h") (Cons (Pair "X" (pad 32)) (Nil))) #x"" 1) #x""))
  (Cons (ok (string-append "GET / HTTP/1.1\r\nHost: h\r\nX: " (string-append (pad 33) "\r\n\r\n")) (ReqBad 431 "head too large"))
  (Cons (ok (string-append "GET / HTTP/1.1\nHost: h\nX: " (string-append (pad 36) "\n\n"))
            (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "Host" "h") (Cons (Pair "X" (pad 36)) (Nil))) #x"" 1) #x""))
  (Cons (ok (string-append "GET / HTTP/1.1\nHost: h\nX: " (string-append (pad 37) "\n\n")) (ReqBad 431 "head too large"))
  (Cons (ok (string-append "GET / HTTP/1.1\r\nHost: h\r\nX: " (pad 36)) (ReqBad 431 "head too large"))
  (Cons (ok "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 11\r\n\r\n" (ReqBad 413 "body too large"))
  (Cons (ok "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 10\r\n\r\n0123456789"
            (ReqDone (internal.srv "POST" "/" "" (Cons (Pair "Host" "h") (internal.cl "10")) (string->bytes "0123456789") 1) #x""))
  (Cons (ok (chunked "a\r\n0123456789\r\n0\r\n\r\n") (posted (string->bytes "0123456789")))
  (Cons (ok (chunked "b\r\n01234567890\r\n0\r\n\r\n") (ReqBad 413 "body too large"))
  (Cons (ok (chunked "6\r\n012345\r\n5\r\n01234\r\n0\r\n\r\n") (ReqBad 413 "body too large"))
  (Cons (ok (chunked (repeat 64 "0")) (ReqBad 400 "bad chunk size"))
  (Cons (ok (chunked (string-append (repeat 62 "0") "\r\n\r\n")) (posted #x""))
  (Cons (ok (chunked (string-append "0\r\nX: " (string-append (pad 58) "\r\n\r\n"))) (ReqBad 400 "trailers too large"))
  (Cons (ok (chunked (string-append "0\r\nX: " (string-append (pad 57) "\r\n\r\n"))) (posted #x""))
  (Cons (internal.req-parses pr split -5 -5 "GET / HTTP/1.1\r\nHost: h\r\n\r\n" (ReqBad 431 "head too large"))
  (Cons (ok (string-append (repeat 2 "\r\n") (string-append "GET / HTTP/1.1\r\nHost: h\r\nX: " (string-append (pad 28) "\r\n\r\n")))
            (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "Host" "h") (Cons (Pair "X" (pad 28)) (Nil))) #x"" 1) #x""))
  (Cons (ok (string-append (repeat 2 "\r\n") (string-append "GET / HTTP/1.1\r\nHost: h\r\nX: " (string-append (pad 29) "\r\n\r\n"))) (ReqBad 431 "head too large"))
  (Cons (ok (repeat 31 "\r\n") (ReqEof))
  (Cons (ok (repeat 33 "\r\n") (ReqBad 431 "head too large"))
  (Cons (internal.req-parses pr split 999 -5 "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 1\r\n\r\na" (ReqBad 413 "body too large"))
  (Nil))))))))))))))))))))))))

; Test-only: Expect: 100-continue (max-body 9).
(def internal.req-continue-examples (fn (pr split)
  (let ((pieces (fn (s) (let ((b (string->bytes s))) (if split (internal.small-pieces b) (Cons b (Nil))))))
        (p (request-parser 999 9))
        (head (fn (v e cl) (string-append "POST / " (string-append v (string-append "\r\nHost: h\r\nExpect: " (string-append e (string-append "\r\nContent-Length: " (string-append cl "\r\n\r\n"))))))))
        (want (fn (v e minor) (ReqDone (internal.srv "POST" "/" "" (Cons (Pair "Host" "h") (Cons (Pair "Expect" e) (internal.cl "3"))) #x"616263" minor) #x""))))
    (Cons (match (internal.feed-until pr (pieces (head "HTTP/1.1" "100-continue" "3")) p)
            ((ReqContinue q) (eq (internal.feed-req pr (pieces "abc") q) (want "HTTP/1.1" "100-continue" 1)))
            (_ false))
    (Cons (match (internal.feed-until pr (pieces (head "HTTP/1.1" "100-Continue" "3")) p) ((ReqContinue q) (eq (pr #x"" q) (ReqBad 400 "connection closed early"))) (_ false))
    (Cons (eq (internal.feed-until pr (Cons (string->bytes (string-append (head "HTTP/1.1" "100-continue" "3") "abc")) (Nil)) p) (want "HTTP/1.1" "100-continue" 1))
    (Cons (eq (internal.feed-req pr (pieces (string-append (head "HTTP/1.1" "100-continue" "3") "abc")) p) (want "HTTP/1.1" "100-continue" 1))
    (Cons (match (internal.feed-until pr (pieces (head "HTTP/1.0" "100-continue" "3")) p) ((ReqNeedMore _) true) (_ false))
    (Cons (match (internal.feed-until pr (pieces (head "HTTP/1.1" "100-continued" "3")) p) ((ReqNeedMore _) true) (_ false))
    (Cons (eq (internal.feed-until pr (pieces (head "HTTP/1.1" "100-continue" "10")) p) (ReqBad 413 "body too large"))
    (Cons (eq (internal.feed-until pr (pieces "GET / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\n\r\n") p)
              (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "Host" "h") (Cons (Pair "Expect" "100-continue") (Nil))) #x"" 1) #x""))
    (Cons (match (internal.feed-until pr (pieces "POST / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nTransfer-Encoding: chunked\r\n\r\n") p)
            ((ReqContinue q) (eq (internal.feed-req pr (pieces "1\r\nx\r\n0\r\n\r\n") q)
                                 (ReqDone (internal.srv "POST" "/" "" (Cons (Pair "Host" "h") (Cons (Pair "Expect" "100-continue") internal.chunked)) #x"78" 1) #x"")))
            (_ false))
    (Nil)))))))))))))

; Test-only: EOF: a clean close before a request, and a close in the middle of one.
(def internal.req-eof-examples (fn (pr split) (let ((ok (fn (s want) (internal.req-parses pr split 999 99 s want))) (early (ReqBad 400 "connection closed early")))
  (Cons (eq (pr #x"" (request-parser 99 99)) (ReqEof))
  (Cons (ok "GET /" early)
  (Cons (ok "\r\n" (ReqEof))
  (Cons (ok "\r\n\n" (ReqEof))
  (Cons (ok "\r\nGET" early)
  (Cons (ok "GET / HTTP/1.1\r\n" early)
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\n" early)
  (Cons (ok "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\nab" early)
  (Cons (ok "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n" early)
  (Nil)))))))))))))

; Test-only: header lines.
(def internal.req-header-examples (fn (pr split) (let ((ok (fn (s want) (internal.req-parses pr split 999 99 s want))) (bad (ReqBad 400 "bad header")))
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX: a\r\n b\r\n\r\n" bad)
  (Cons (ok "GET / HTTP/1.1\r\n Host: h\r\n\r\n" bad)
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX :1\r\n\r\n" bad)
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nnocolon\r\n\r\n" bad)
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX: a\rb\r\n\r\n" bad)
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX\r\n\r\n" bad)
  (Cons (ok "GET / HTTP/1.1\nHost: h\n\n" (internal.get-h "/" ""))
  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX:  a b \t\r\nY:\r\n\r\n"
            (ReqDone (internal.srv "GET" "/" "" (Cons (Pair "Host" "h") (Cons (Pair "X" "a b") (Cons (Pair "Y" "") (Nil)))) #x"" 1) #x""))
  (Nil))))))))))))

; Test-only: queries: split, + and percent-decoded; the path stays raw.
(def internal.req-query-examples (fn (pr split) (let ((ok (fn (s want) (internal.req-parses pr split 999 99 s want)))
                                                  (got (fn (path q qs) (ReqDone (SrvRequest "GET" path q qs internal.host-h #x"" (Pair "" 0) 1 (Nil)) #x"")))
                                                  (line (fn (t) (string-append "GET " (string-append t " HTTP/1.1\r\nHost: h\r\n\r\n")))))
  (Cons (ok (line "/p?a=1&b=%20x+y&&c") (got "/p" "a=1&b=%20x+y&&c" (Cons (Pair "a" "1") (Cons (Pair "b" " x y") (Cons (Pair "c" "") (Nil))))))
  (Cons (ok (line "/p?k=%zz") (got "/p" "k=%zz" (Cons (Pair "k" "%zz") (Nil))))
  (Cons (ok (line "/p?k=%C3%A9") (got "/p" "k=%C3%A9" (Cons (Pair "k" "é") (Nil))))
  (Cons (ok (line "/a%20b+c") (got "/a%20b+c" "" (Nil)))
  (Nil))))))))

; Test-only: where the parser waits, fed whole (no EOF): the state it holds, as
; internal.parser-waits pins the response parser's. A ReqContinue parser has taken the head.
(def internal.req-wait-examples (fn (pr)
  (let ((at (fn (mb s want) (eq (internal.feed-until pr (Cons (string->bytes s) (Nil)) (request-parser 999 mb)) want)))
        (post (fn (hs) (internal.srv "POST" "/" "" (Cons (Pair "Host" "h") hs) #x"" 1)))
        (te "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n"))
    (Cons (at 99 "\r\n" (ReqNeedMore (ReqParser 999 99 #x"" (internal.ReqHead 0 2 (Nil)))))
    (Cons (at 99 "\r\nGE" (ReqNeedMore (ReqParser 999 99 #x"4745" (internal.ReqHead 2 2 (Nil)))))
    (Cons (at 99 "GET / HTTP/1.1\r\nHost: h"
              (ReqNeedMore (ReqParser 999 99 (string->bytes "Host: h") (internal.ReqHead 7 16 (Cons (string->bytes "GET / HTTP/1.1") (Nil))))))
    (Cons (at 99 "GET / HTTP/1.1\r\nHost: h\r\n"
              (ReqNeedMore (ReqParser 999 99 #x"" (internal.ReqHead 0 25 (Cons (string->bytes "Host: h") (Cons (string->bytes "GET / HTTP/1.1") (Nil)))))))
    (Cons (at 9 "POST / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n"
              (ReqContinue (ReqParser 999 9 #x"" (internal.ReqBody (post (Cons (Pair "Expect" "100-continue") (internal.cl "3"))) (internal.Sized 3) (Nil) 0))))
    (Cons (at 99 "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 5\r\n\r\nhe"
              (ReqNeedMore (ReqParser 999 99 #x"" (internal.ReqBody (post (internal.cl "5")) (internal.Sized 3) (Cons (Pair 0 #x"6865") (Nil)) 0))))
    (Cons (at 99 (string-append te "5")
              (ReqNeedMore (ReqParser 999 99 #x"35" (internal.ReqBody (post internal.chunked) (internal.ChunkLine 1) (Nil) 0))))
    (Cons (at 99 (string-append te "5\r\nhe")
              (ReqNeedMore (ReqParser 999 99 #x"" (internal.ReqBody (post internal.chunked) (internal.ChunkData 3) (Cons (Pair 0 #x"6865") (Nil)) 2))))
    (Cons (at 99 (string-append te "1\r\na\r\n0\r\nX: 1\r\nY")
              (ReqNeedMore (ReqParser 999 99 #x"59" (internal.ReqBody (post internal.chunked) (internal.Trailer 1 6) (Cons (Pair 0 #x"61") (Nil)) 1))))
    (Nil)))))))))))))

; Every example group fed whole (the law over them; the spec has a property per group, each fed
; whole and in pieces of 1 and 2 bytes).
(def internal.req-examples (fn () (all (fn (x) x)
  (append (internal.req-line-examples parse-request false) (append (internal.req-host-examples parse-request false) (append (internal.req-framing-examples parse-request false)
  (append (internal.req-limit-examples parse-request false) (append (internal.req-continue-examples parse-request false) (append (internal.req-eof-examples parse-request false)
  (append (internal.req-header-examples parse-request false) (append (internal.req-query-examples parse-request false) (internal.req-wait-examples parse-request))))))))))))

; The request parser's laws, under which the gate mutates its helpers (LAW_TARGETS): generated
; requests printed by print-request and parsed back (spec §7's round trip and chunk
; independence), chunked requests, and the examples fed whole. A mutant that loses where the
; head or body stood between chunks shows in the waits group, which pins the parser's state
; (the spec feeds every group in pieces too; all of them in pieces would not fit one law's step
; budget).
(law internal.requests-parse-back (fn (n ps q hs body extra cuts) (internal.requests-agree parse-request n ps q hs body extra cuts)))
(law internal.chunked-requests-parse-back (fn (n hs body cuts trailers lf) (internal.chunked-requests-agree parse-request n hs body cuts trailers lf)))
(law internal.req-examples-hold (fn () (internal.req-examples)))

; stream's body is the producer's pieces, in order, with a producer that holds a Ref, as a
; handler's may (a spec's properties see e at [], where a producer cannot).
(law internal.stream-pieces (fn (c t xs) (internal.resp-is (stream c t (internal.pieces xs)) c (Cons (Pair "Content-Type" t) (Nil)) (fold bytes-append #x"" xs))))

; ---------------------------------------------------------------- router laws

; Precedence (plan A7, investigation d), methods, 404/405 and HEAD (A8), and mount (A6), each
; with the routes in both orders where order should not matter. The gate mutates select,
; route-key, path-segs, best and allow under each, and mount under its laws (LAW_TARGETS).
(law internal.literal-beats-param (fn (w first) (let ((s (internal.word w)))
  (eq (internal.pick "GET" (string-append "/" s)
        (internal.two first (route-get (string-append "/" s) (internal.tag 201)) (route-get "/:p" (internal.tag 202))))
      (internal.Chose (internal.at first 0) (Nil))))))
(law internal.param-beats-rest (fn (w first) (let ((s (internal.word w)) (r (internal.two first (route-get "/:p" (internal.tag 1)) (route-get "/*r" (internal.tag 2)))))
  (if (eq (internal.pick "GET" (string-append "/" s) r) (internal.Chose (internal.at first 0) (Cons (Pair "p" s) (Nil))))
      (eq (internal.pick "GET" (string-append "/" (string-append s "/x")) r) (internal.Chose (internal.at first 1) (Cons (Pair "r" (string-append s "/x")) (Nil))))
      false))))
(law internal.exact-beats-empty-rest (fn (w first) (let ((s (string-append "/" (internal.word w))))
  (eq (internal.pick "GET" s (internal.two first (route-get s (internal.tag 1)) (route-get (string-append s "/*r") (internal.tag 2))))
      (internal.Chose (internal.at first 0) (Nil))))))
(law internal.leftmost-segment-decides (fn (w v first) (let ((a (internal.word w)) (b (internal.word v)))
  (eq (internal.pick "GET" (string-append "/" (string-append a (string-append "/" b)))
        (internal.two first (route-get (string-append "/" (string-append a "/:y")) (internal.tag 1))
                            (route-get (string-append "/:x/" b) (internal.tag 2))))
      (internal.Chose (internal.at first 0) (Cons (Pair "y" b) (Nil)))))))
(law internal.ties-go-to-declaration-order (fn (w) (let ((s (string-append "/" (internal.word w))))
  (eq (internal.pick "GET" s (routes (Cons (route-get "/:a" (internal.tag 1)) (Cons (route-get "/:b" (internal.tag 2)) (Nil)))))
      (internal.Chose 0 (Cons (Pair "a" (internal.word w)) (Nil)))))))
(law internal.params-are-captured-and-decoded (fn (w v) (let ((a (internal.word w)) (b (internal.word v)))
  (eq (internal.pick "GET" (string-append "/u/" (string-append a (string-append "%20/p/" b)))
        (routes (Cons (route-get "/u/:id/p/:pid" (internal.tag 1)) (Nil))))
      (internal.Chose 0 (Cons (Pair "id" (string-append a " ")) (Cons (Pair "pid" b) (Nil))))))))
(law internal.methods-filter-before-precedence (fn (w) (let ((s (internal.word w)))
  (eq (internal.pick "GET" (string-append "/u/" s)
        (routes (Cons (route-post (string-append "/u/" s) (internal.tag 1)) (Cons (route-get "/u/:id" (internal.tag 2)) (Nil)))))
      (internal.Chose 1 (Cons (Pair "id" s) (Nil)))))))
(law internal.wrong-method-is-405 (fn (w) (let ((s (string-append "/" (internal.word w))))
  (eq (internal.pick "DELETE" s (routes (Cons (route-post s (internal.tag 1)) (Cons (route-get "/:x" (internal.tag 2)) (Cons (route-post "/:y" (internal.tag 3)) (Nil))))))
      (internal.Wrong (Cons "GET" (Cons "HEAD" (Cons "POST" (Nil)))))))))
(law internal.only-slash-paths-match (fn (w) (let ((r (routes (Cons (route-any "/:x" (internal.tag 1)) (Cons (route-any "/*r" (internal.tag 2)) (Nil))))))
  (if (eq (internal.pick "OPTIONS" "*" r) (internal.NoRoute)) (eq (internal.pick "GET" (internal.word w) r) (internal.NoRoute)) false))))
(law internal.no-match-is-404 (fn (w) (eq (internal.pick "GET" (string-append "/a/" (internal.word w)) (routes (Cons (route-get "/b/:x" (internal.tag 1)) (Nil))))
                                         (internal.NoRoute))))
(law internal.head-falls-back-to-get (fn (w first) (let ((s (string-append "/" (internal.word w))))
  (if (eq (internal.pick "HEAD" s (routes (Cons (route-get s (internal.tag 1)) (Nil)))) (internal.Chose 0 (Nil)))
      (eq (internal.pick "HEAD" s (internal.two first (route-get s (internal.tag 1)) (route-head "/:x" (internal.tag 2))))
          (internal.Chose (internal.at first 1) (Cons (Pair "x" (internal.word w)) (Nil))))
      false))))
(law internal.any-matches-every-method (fn (w m) (let ((s (string-append "/" (internal.word w))) (method (internal.word m)))
  (eq (internal.pick method s (routes (Cons (route-any s (internal.tag 1)) (Nil)))) (internal.Chose 0 (Nil))))))
(law internal.mount-prefixes (fn (w v) (let ((p (string-append "/" (internal.word w))) (q (string-append "/" (internal.word v))))
  (let ((sub (routes (Cons (route-get q (internal.tag 1)) (Cons (route-get "/:z" (internal.tag 2)) (Nil))))))
    (eq (internal.pick "GET" (string-append p q) (mount p sub (routes (Nil))))
        (internal.pick "GET" q sub))))))
(law internal.mount-keeps-global-precedence (fn (w) (let ((s (internal.word w)))
  (eq (internal.pick "GET" (string-append "/api/" s)
        (mount "/api" (routes (Cons (route-get "/:p" (internal.tag 1)) (Nil)))
               (routes (Cons (route-get (string-append "/api/" s) (internal.tag 2)) (Nil)))))
      (internal.Chose 0 (Nil))))))
(law internal.mount-root-is-the-prefix (fn () (eq (internal.pick "GET" "/api" (mount "/api" (routes (Cons (route-get "/" (internal.tag 1)) (Nil))) (routes (Nil))))
                                                 (internal.Chose 0 (Nil)))))

; Handlers of different rows share one table (plan A28, T0-3): internal.echo-id, unannotated and
; written without exn, beside one that keeps a count in a Ref; router-handler reaches each.
(law internal.handlers-mix (fn (w) (let ((id (internal.word w)) (n (ref 0)))
  (let ((h (router-handler (routes (Cons (route-get "/u/:id" internal.echo-id)
                                   (Cons (route-post "/c" (fn (req) (let ((u (ref-set! (+ (ref-get n) 1) n))) (text 200 (from-int (ref-get n))))))
                                   (Nil)))))))
    (if (eq (internal.body-bytes (h (make-request "GET" (string-append "/u/" id) (Nil) #x""))) (string->bytes id))
      (if (eq (internal.body-bytes (h (make-request "POST" "/c" (Nil) #x""))) (string->bytes "1"))
        (eq (internal.body-bytes (h (make-request "POST" "/c" (Nil) #x""))) (string->bytes "2"))
        false)
      false)))))

; ---------------------------------------------------------------- middleware laws

; wrap composes middleware: it is associative, internal.ident is its identity on both sides, and
; the outer middleware sees the inner one's response (its header is added after).
(law internal.wrap-is-associative (fn (a b c w) (let ((req (make-request "GET" (string-append "/" (internal.word w)) (Nil) #x"")))
  (eq (internal.seen ((wrap (wrap (internal.add a) (internal.add b)) (internal.add c)) internal.echo) req)
      (internal.seen ((wrap (internal.add a) (wrap (internal.add b) (internal.add c))) internal.echo) req)))))
(law internal.wrap-has-an-identity (fn (a w) (let ((req (make-request "GET" (string-append "/" (internal.word w)) (Nil) #x"")) (m (internal.add a)))
  (if (eq (internal.seen ((wrap internal.ident m) internal.echo) req) (internal.seen (m internal.echo) req))
      (eq (internal.seen ((wrap m internal.ident) internal.echo) req) (internal.seen (m internal.echo) req))
      false))))
(law internal.wrap-runs-outer-first (fn () (let ((req (make-request "GET" "/" (Nil) #x"")))
  (eq (resp-headers ((wrap (internal.add "a") (internal.add "b")) internal.echo req))
      (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Cons (Pair "x-b" "1") (Cons (Pair "x-a" "1") (Nil))))))))

; recover-with logs exactly one line for a fault and none for an answer, into a Ref, as the
; server's log would keep them.
(law internal.recover-logs-once (fn (w) (let ((p (string-append "/" (internal.word w))) (lines (ref (Nil))))
  (let ((log (fn (l) (ref-set! (Cons l (ref-get lines)) lines))))
    (let ((good (resp-status ((internal.recover-with log internal.echo) (internal.get p)))))
      (let ((bad (resp-status ((internal.recover-with log internal.boom) (internal.get p)))))
        (if (eq good 200) (if (eq bad 500) (eq (ref-get lines) (Cons (string-append "500 GET " (string-append p ": eval.panic: boom")) (Nil))) false) false)))))))

; timeout-each passes a Chunks body through, and does not time it (plan A17): the producer, holding
; a Ref, sleeps 50 ms before each piece under a 10 ms limit, and still gives every piece.
(law internal.timeout-keeps-chunks (fn (xs) (internal.resp-is ((timeout-each 10 (fn (req) (stream 200 "x/y" (let ((p (internal.pieces xs))) (fn () (let ((u (sleep 50))) (p unit))))))) (internal.get "/"))
                                                              200 (Cons (Pair "Content-Type" "x/y") (Nil)) (fold bytes-append #x"" xs))))

; timeout-each answers 504 for a handler slower than its limit and passes a fast enough one's
; response through; a negative or zero limit expires at once for a handler that sleeps.
(law internal.timeout-answers-504 (fn () (let ((call (fn (ms) ((timeout-each ms internal.slow) (internal.get "/")))))
  (all (fn (x) x)
    (Cons (internal.resp-is (call 10) 504 (internal.text-type "text/plain") (string->bytes "Gateway Timeout"))
    (Cons (internal.resp-is (call 100) 200 (internal.text-type "text/plain") (string->bytes "late"))
    (Cons (eq (resp-status (call 0)) 504)
    (Cons (eq (resp-status (call -1)) 504)
    (Nil)))))))))

; ---------------------------------------------------------------- connection laws

; Test-only: an internal.Io over reads, in memory (plan A16): each read waits gap ms, then takes
; the next of reads (Eof after the last), and when trace logs "idle read" or "read"; writes are
; appended to out while it holds at most room bytes (a write past that fails, as to a peer
; gone); log lines are kept in lines (last first); mark gives idle-stop for an idle mark and
; busy-stop for a busy one, and when trace logs "idle" or "busy"; linger, when trace, logs
; "linger". busy-stop models a server stopping once the first read is in: server-stop closes the
; idle connections, so a later read while the connection is marked idle gives Eof (and takes
; nothing).
(def internal.mem-io (fn (gap room trace idle-stop busy-stop reads out lines) (let ((left (ref reads)) (idle-now (ref true)) (done (ref 0)))
  (let ((note (fn (l) (if trace (ref-set! (Cons l (ref-get lines)) lines) unit))))
    (internal.Io
      (fn (idle) (let ((u (if (> gap 0) (sleep gap) unit)) (v (note (if idle "idle read" "read"))))
        (if (if busy-stop (if (ref-get idle-now) (> (ref-get done) 0) false) false) (internal.Eof)
          (let ((x (ref-set! (+ (ref-get done) 1) done)))
            (match (ref-get left) ((Nil) (internal.Eof)) ((Cons r rest) (let ((w (ref-set! rest left))) r)))))))
      (fn (b) (let ((all (bytes-append (ref-get out) b)))
        (if (> (bytes-length all) room) false (let ((u (ref-set! all out))) true))))
      (fn (idle) (let ((u (ref-set! idle idle-now)) (v (note (if idle "idle" "busy")))) (if idle idle-stop busy-stop)))
      (fn (l) (ref-set! (Cons l (ref-get lines)) lines))
      (fn () (note "linger")))))))
; Test-only: what internal.serve-conn writes, and the lines it logs in order, serving app under
; opts on (internal.mem-io gap room trace idle-stop busy-stop reads).
(def internal.run-io (fn (opts gap room trace idle-stop busy-stop reads app) (let ((out (ref #x"")) (lines (ref (Nil))))
  (let ((u (internal.serve-conn opts (internal.mem-io gap room trace idle-stop busy-stop reads out lines) app #x"")))
    (Pair (ref-get out) (reverse (ref-get lines)))))))
; Test-only: run-io without gaps, a write limit or a trace.
(def internal.run-reads (fn (opts idle-stop busy-stop reads app) (internal.run-io opts 0 4611686018427387903 false idle-stop busy-stop reads app)))
; Test-only: reads of the pieces of s.
(def internal.gots (fn (ss) (map (fn (s) (internal.Got (string->bytes s))) ss)))
; Test-only: run-reads with server-defaults, nobody stopping.
(def internal.run-conn (fn (reads app) (internal.run-reads server-defaults false false reads app)))

; Test-only: the exact response text/plain gives for body with status code, written out: status
; line, Content-Type, Content-Length, then Connection: close when close.
(def internal.expect-text (fn (code body close)
  (string->bytes (string-append "HTTP/1.1 " (string-append (from-int code) (string-append " " (string-append (internal.reason code)
    (string-append "\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: " (string-append (from-int (bytes-length (string->bytes body)))
      (string-append (if close "\r\nConnection: close" "") (string-append "\r\n\r\n" body)))))))))))
; Test-only: the exact response for a request the server refuses with status code and reason
; why: why as text, and Connection: close.
(def internal.expect-error (fn (code why) (internal.expect-text code why true)))
; Test-only: two pipelined GETs for /a and /b.
(def internal.two-requests (fn (a b) (string->bytes (string-append "GET /" (string-append a (string-append " HTTP/1.1\r\nHost: h\r\n\r\nGET /" (string-append b " HTTP/1.1\r\nHost: h\r\n\r\n")))))))
; Test-only: a GET for path p (HTTP/1.1).
(def internal.get-text (fn (p) (string-append "GET " (string-append p " HTTP/1.1\r\nHost: h\r\n\r\n"))))

; Two requests on one connection get two answers, in order, the connection kept open between
; them (plan A13).
(law internal.keep-alive-answers-each-request (fn (w v) (let ((a (internal.word w)) (b (internal.word v)))
  (eq (http-test-raw (internal.two-requests a b) internal.echo)
      (bytes-append (internal.expect-text 200 (string-append "/" a) false) (internal.expect-text 200 (string-append "/" b) false))))))

; A bad request is refused and the connection closed: no handler runs, and the request after it
; is never answered.
(law internal.bad-requests-close-without-the-handler (fn () (eq (http-test-raw (string->bytes "GET / HTTP/1.1\r\n\r\nGET /x HTTP/1.1\r\nHost: h\r\n\r\n") (internal.tag 299))
  (internal.expect-error 400 "missing or repeated host"))))

; An HTTP/1.0 request without Connection: keep-alive is answered, then the connection closes.
(law internal.http-1-0-closes (fn () (eq (http-test-raw (string->bytes "GET /a HTTP/1.0\r\n\r\nGET /b HTTP/1.0\r\n\r\n") internal.echo)
  (internal.expect-text 200 "/a" true))))

; Pipelined requests, cut into reads anywhere, are answered in order, one each.
(law internal.pipelined-requests-in-order (fn (ws cuts) (let ((ps (map (fn (w) (string-append "/" (internal.word w))) (take 4 ws))))
  (let ((input (string->bytes (join "" (map internal.get-text ps)))))
    (eq (internal.run-conn (map (fn (b) (internal.Got b)) (filter (fn (b) (> (bytes-length b) 0)) (internal.cut-into input cuts))) internal.echo)
        (Pair (fold bytes-append #x"" (map (fn (p) (internal.expect-text 200 p false)) ps)) (Nil)))))))

; Expect: 100-continue gets the interim response once the head has arrived, then the answer.
(law internal.continue-comes-first (fn (b) (let ((n (from-int (bytes-length b))))
  (let ((head (string-append "POST /e HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: " (string-append n "\r\n\r\n"))))
    (if (eq (bytes-length b) 0) true
      (if (eq (internal.run-conn (Cons (internal.Got (string->bytes head)) (Cons (internal.Got b) (Nil))) internal.body-length)
              (Pair (bytes-append (string->bytes "HTTP/1.1 100 Continue\r\n\r\n") (internal.expect-text 200 n false)) (Nil)))
          (eq (internal.run-conn (Cons (internal.Got (bytes-append (string->bytes head) b)) (Nil)) internal.body-length)
              (Pair (internal.expect-text 200 n false) (Nil)))
          false))))))

; Timeouts (plan A17): none while idle closes quietly; none in the middle of a head is 408; a
; handler slower than what is left of request-timeout is 408; a fast enough one answers.
(law internal.timeouts-are-408 (fn () (let ((get (internal.gots (Cons (internal.get-text "/a") (Nil)))) (none (Pair #x"" (Nil))))
  (all (fn (x) x)
    (Cons (eq (internal.run-conn (append get (Cons (internal.TimedOut) get)) internal.echo) (Pair (internal.expect-text 200 "/a" false) (Nil)))
    (Cons (eq (internal.run-conn (Cons (internal.TimedOut) get) internal.echo) none)
    (Cons (eq (internal.run-conn (append (internal.gots (Cons "GET /a HTTP/1.1\r\nHo" (Nil))) (Cons (internal.TimedOut) (Nil))) internal.echo)
              (Pair (internal.expect-error 408 "request timeout") (Nil)))
    (Cons (eq (internal.run-reads (server-opts 999 999 10 99 1) false false get internal.slow) (Pair (internal.expect-error 408 "request timeout") (Nil)))
    (Cons (eq (internal.run-reads (server-opts 999 999 100 99 1) false false (append get get) internal.slow)
              (Pair (bytes-append (internal.expect-text 200 "late" false) (internal.expect-text 200 "late" false)) (Nil)))
    (Nil))))))))))

; A fault in the handler is a 500, logged once per request (plan A26), and the connection serves
; on; a response the server cannot write is a 500 too, logged.
(law internal.faults-are-500s (fn (w) (let ((p (string-append "/" (internal.word w))) (e500 (internal.expect-text 500 "Internal Server Error" false)))
  (if (eq (internal.run-conn (internal.gots (Cons (internal.get-text p) (Cons (internal.get-text p) (Nil)))) internal.boom)
          (Pair (bytes-append e500 e500) (Cons (string-append "500 GET " (string-append p ": eval.panic: boom")) (Cons (string-append "500 GET " (string-append p ": eval.panic: boom")) (Nil)))))
      (eq (internal.run-conn (internal.gots (Cons (internal.get-text p) (Nil))) (fn (req) (SrvResponse 200 (Cons (Pair "X" "a\nb") (Nil)) (BodyFull #x""))))
          (Pair e500 (Cons (string-append "500 GET " (string-append p ": http.bad_response: header X")) (Nil))))
      false))))

; More of the loop: limits, HEAD, HTTP/1.0 keep-alive, Connection: close, EOF in the middle of a
; request, a stopping server, and an empty connection.
(law internal.connection-examples (fn () (let ((get (internal.gots (Cons (internal.get-text "/a") (Nil)))))
  (all (fn (x) x)
    (Cons (eq (internal.run-reads (server-opts 20 5 999 999 1) false false get internal.echo) (Pair (internal.expect-error 431 "head too large") (Nil)))
    (Cons (eq (internal.run-reads (server-opts 999 5 999 999 1) false false (internal.gots (Cons "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 6\r\n\r\n" (Nil))) internal.echo)
              (Pair (internal.expect-error 413 "body too large") (Nil)))
    (Cons (eq (internal.run-conn (internal.gots (Cons "HEAD /ab HTTP/1.1\r\nHost: h\r\n\r\n" (Nil))) internal.echo)
              (Pair (string->bytes "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 3\r\n\r\n") (Nil)))
    (Cons (eq (internal.run-conn (internal.gots (Cons "GET /a HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /b HTTP/1.0\r\n\r\n" (Nil))) internal.echo)
              (Pair (bytes-append (string->bytes "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\n/a")
                                  (internal.expect-text 200 "/b" true)) (Nil)))
    (Cons (eq (internal.run-conn (internal.gots (Cons "GET /a HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n" (Cons (internal.get-text "/b") (Nil)))) internal.echo)
              (Pair (internal.expect-text 200 "/a" true) (Nil)))
    (Cons (eq (internal.run-conn (internal.gots (Cons "GET /a HTTP/1.1\r\nHo" (Nil))) internal.echo) (Pair (internal.expect-error 400 "connection closed early") (Nil)))
    (Cons (eq (internal.run-conn (internal.gots (Cons "\r\n" (Nil))) internal.echo) (Pair #x"" (Nil)))
    (Cons (eq (internal.run-conn (Nil) internal.echo) (Pair #x"" (Nil)))
    (Cons (eq (internal.run-reads server-defaults true false get internal.echo) (Pair #x"" (Nil)))
    (Cons (eq (internal.run-reads server-defaults false true (append get get) internal.echo) (Pair (internal.expect-text 200 "/a" true) (Nil)))
    (Cons (eq (internal.run-conn (internal.gots (Cons "GET / HTTP/2.0\r\nHost: h\r\n\r\n" (Nil))) internal.echo) (Pair (internal.expect-error 505 "http version not supported") (Nil)))
    (Nil))))))))))))))))

; Reads in the idle phase are idle reads (idle-timeout), reads within a request are not (the
; marks: idle before the idle read, busy once the head is in and again once the handler has
; answered); a request's time runs from its first byte, through later reads, to the handler's
; answer: a 60 ms read and a 50 ms handler fit 120 ms of request-timeout, not 100.
(law internal.request-time-starts-at-the-first-byte (fn () (let ((reads (internal.gots (Cons "GET /a HTTP/1.1\r\nHo" (Cons "st: h\r\n\r\n" (Nil))))) (big 4611686018427387903))
  (all (fn (x) x)
    (Cons (eq (internal.run-io server-defaults 0 big true false false reads internal.echo)
              (Pair (internal.expect-text 200 "/a" false) (Cons "idle" (Cons "idle read" (Cons "read" (Cons "busy" (Cons "busy" (Cons "idle" (Cons "idle read" (Nil))))))))))
    (Cons (eq (internal.run-io (server-opts 999 999 120 999 1) 60 big false false false reads internal.slow) (Pair (internal.expect-text 200 "late" false) (Nil)))
    (Cons (eq (internal.run-io (server-opts 999 999 100 999 1) 60 big false false false reads internal.slow) (Pair (internal.expect-error 408 "request timeout") (Nil)))
    (Nil))))))))

; A write that fails (the peer is gone) ends the connection: after a failed head or body no
; other request is answered, and after a failed 100 Continue the body is not read.
(law internal.write-failures-close (fn () (let ((seen (ref (Nil))))
  (let ((app (fn (req) (let ((u (ref-set! (Cons (req-path req) (ref-get seen)) seen))) (text 200 (req-path req)))))
        (two (internal.gots (Cons (string-append (internal.get-text "/a") (internal.get-text "/b")) (Nil))))
        (head-a (bytes-length (internal.expect-text 200 "/a" false))))
    (let ((run (fn (room reads) (let ((u (ref-set! (Nil) seen))) (let ((r (internal.run-io server-defaults 0 room false false false reads app))) (Pair r (ref-get seen)))))))
      (all (fn (x) x)
        (Cons (eq (run (- head-a 2) two) (Pair (Pair (bytes-slice 0 (- head-a 2) (internal.expect-text 200 "/a" false)) (Nil)) (Cons "/a" (Nil))))
        (Cons (eq (run 10 two) (Pair (Pair #x"" (Nil)) (Cons "/a" (Nil))))
        (Cons (eq (run 0 (internal.gots (Cons "POST /c HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 1\r\n\r\n" (Cons "x" (Nil))))) (Pair (Pair #x"" (Nil)) (Nil)))
        (Nil))))))))))

; A stop spares a request in flight (plan A14: its head is complete): with the server stopping
; once the first read is in, a request whose body is still to read is read and answered, with
; Connection: close, after an interim 100 Continue too; a request in the middle of its head is
; idle, and the stop closes it (its next read is EOF).
(law internal.stop-spares-requests-in-flight (fn () (let ((run (fn (ss) (internal.run-reads server-defaults false true (internal.gots ss) internal.body-length))))
  (all (fn (x) x)
    (Cons (eq (run (Cons "POST /e HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\na" (Cons "bc" (Nil)))) (Pair (internal.expect-text 200 "3" true) (Nil)))
    (Cons (eq (run (Cons "POST /e HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n" (Cons "abc" (Nil))))
              (Pair (bytes-append (string->bytes "HTTP/1.1 100 Continue\r\n\r\n") (internal.expect-text 200 "3" true)) (Nil)))
    (Cons (eq (run (Cons "GET /a HTTP/1.1\r\nHo" (Cons "st: h\r\n\r\n" (Nil)))) (Pair (internal.expect-error 400 "connection closed early") (Nil)))
    (Nil))))))))

; A stop while the handler runs (its request in flight, the connection marked busy) closes the
; connection after the answer, with Connection: close; the pipelined request after it is not
; answered.
(law internal.a-stop-during-the-handler-closes-after-it (fn () (let ((stopped (ref false)) (out (ref #x"")) (lines (ref (Nil))))
  (let ((io (match (internal.mem-io 0 4611686018427387903 false false false (Cons (internal.Got (internal.two-requests "a" "b")) (Nil)) out lines)
              ((internal.Io r w m l g) (internal.Io r w (fn (idle) (if (ref-get stopped) true (m idle))) l g))))
        (app (fn (req) (let ((u (ref-set! true stopped))) (internal.echo req)))))
    (let ((u (internal.serve-conn server-defaults io app #x"")))
      (eq (ref-get out) (internal.expect-text 200 "/a" true)))))))

; ---------------------------------------------------------------- streaming laws

; Test-only: N4's client parser (response-parser, 1000000 bytes at most) on out, then EOF, for a
; response to method: (Some (Pair status body)) when out is one whole response and nothing after
; it, else None.
(def internal.client-reads (fn (method out)
  (option-map (fn (r) (match r ((HttpResponse c _ _ b) (Pair c b)))) (internal.client-reads-full method out))))
; Test-only: internal.client-reads, keeping the whole HttpResponse.
(def internal.client-reads-full (fn (method out)
  (let ((done (fn (s) (match s ((HttpDone r rest) (if (eq (bytes-length rest) 0) (Some r) (None))) (_ (None))))))
    (match (parse-response out (response-parser method 1000000))
      ((HttpNeedMore q) (done (parse-response #x"" q)))
      (s (done s))))))
; Test-only: a GET for path p (HTTP/1.1), as bytes.
(def internal.one-request (fn (p) (string->bytes (internal.get-text p))))
; Test-only: a streaming handler: /f gives "a", then faults ("mid"); /h faults if it is called
; at all; any other path gives "", "a", "", then a to z (26 bytes: 1a in hex).
(def internal.streamer (fn (req) (let ((p (req-path req)))
  (stream 200 "x/y" (if (eq p "/f") (let ((n (ref 0))) (fn () (if (eq (ref-get n) 0) (let ((u (ref-set! 1 n))) (Some #x"61")) (panic "mid"))))
                      (if (eq p "/h") (fn () (panic "called"))
                        (internal.pieces (Cons #x"" (Cons #x"61" (Cons #x"" (Cons (string->bytes "abcdefghijklmnopqrstuvwxyz") (Nil))))))))))))

; A Chunks body goes out chunked (plan A12), and N4's client reads it back as the pieces joined:
; the empty ones are skipped, not sent as a last chunk.
(law internal.chunked-responses-parse-back (fn (pieces) (let ((bs (map string->bytes pieces)))
  (eq (internal.client-reads "GET" (http-test-raw (internal.one-request "/") (fn (req) (stream 200 "text/plain" (internal.pieces bs)))))
      (Some (Pair 200 (fold bytes-append #x"" bs)))))))

; A fault in the producer mid-stream ends the body without its last chunk (spec §4): N4's client
; reads "1\r\na\r\n", then EOF, which is no whole response.
(law internal.a-fault-mid-stream-has-no-terminator (fn () (let ((out (http-test-raw (internal.one-request "/")
       (fn (req) (stream 200 "text/plain" (let ((n (ref 0))) (fn () (if (eq (ref-get n) 0) (let ((u (ref-set! 1 n))) (Some #x"61")) (panic "mid")))))))))
  (eq (internal.client-reads "GET" out) (None)))))

; Streaming, byte for byte (plan A12, A17): chunked with the sizes in lower-case hex and the empty
; pieces skipped, the connection kept open; a fault mid-stream logged once (as an abort: the 200's
; head has gone out), the body cut short and the connection closed (the next request is not
; answered); HEAD sends the head only and never calls the producer; HTTP/1.0 gets the pieces as
; they are, close-delimited, even when it asked for keep-alive.
(law internal.stream-examples (fn () (let ((h1 "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n")
                                         (h0 "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nConnection: close\r\n\r\n")
                                         (az "abcdefghijklmnopqrstuvwxyz")
                                         (run (fn (s) (internal.run-conn (internal.gots (Cons s (Nil))) internal.streamer))))
  (let ((body (join "" (Cons "1\r\na\r\n1a\r\n" (Cons az (Cons "\r\n0\r\n\r\n" (Nil))))))
        (mid (Cons "abort GET /f: eval.panic: mid" (Nil))))
    (all (fn (x) x)
      (Cons (eq (run (string-append (internal.get-text "/a") (internal.get-text "/a")))
                (Pair (string->bytes (join "" (Cons h1 (Cons body (Cons h1 (Cons body (Nil))))))) (Nil)))
      (Cons (eq (run (string-append (internal.get-text "/f") (internal.get-text "/a")))
                (Pair (string->bytes (string-append h1 "1\r\na\r\n")) mid))
      (Cons (eq (run (string-append "HEAD /h HTTP/1.1\r\nHost: h\r\n\r\n" (internal.get-text "/a")))
                (Pair (string->bytes (join "" (Cons h1 (Cons h1 (Cons body (Nil)))))) (Nil)))
      (Cons (eq (run "GET /a HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /a HTTP/1.0\r\n\r\n")
                (Pair (string->bytes (join "" (Cons h0 (Cons "a" (Cons az (Nil)))))) (Nil)))
      (Cons (eq (run "GET /f HTTP/1.0\r\n\r\n") (Pair (string->bytes (string-append h0 "a")) mid))
      (Nil)))))))))))

; A write that fails mid-stream (the peer is gone) stops the stream: the producer is not called
; again, and the connection closes (the pipelined request after it is never handled).
(law internal.a-failed-write-stops-the-stream (fn () (let ((calls (ref 0)) (handled (ref 0)) (h1 "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n"))
  (let ((app (fn (req) (let ((v (ref-set! (+ (ref-get handled) 1) handled)))
                         (stream 200 "x/y" (let ((p (internal.pieces (Cons #x"61" (Cons #x"62" (Nil))))))
                                             (fn () (let ((u (ref-set! (+ (ref-get calls) 1) calls))) (p unit))))))))
        (reads (internal.gots (Cons (string-append (internal.get-text "/") (internal.get-text "/")) (Nil)))))
    (let ((r (internal.run-io server-defaults 0 (+ (bytes-length (string->bytes h1)) 6) false false false reads app)))
      (eq (Pair r (Pair (ref-get calls) (ref-get handled))) (Pair (Pair (string->bytes (string-append h1 "1\r\na\r\n")) (Nil)) (Pair 2 1))))))))

; internal.send-pieces says whether the body went out whole, raw as chunked: true after the last
; piece, false after a fault (logged as an abort) or a failed write. internal.send-body gives false
; after a raw body all the same (it ends only at the close), and a chunked body's wholeness.
(law internal.send-pieces-says-whole (fn () (let ((send (fn (chunked room f) (let ((out (ref #x"")) (lines (ref (Nil))))
                                                    (let ((r (internal.send-pieces (internal.mem-io 0 room false false false (Nil) out lines) internal.no-request chunked f)))
                                                      (Pair r (Pair (ref-get out) (ref-get lines)))))))
                                                (ok (fn () (internal.pieces (Cons #x"61" (Nil)))))
                                                (bad (fn () (let ((n (ref 0))) (fn () (if (eq (ref-get n) 0) (let ((u (ref-set! 1 n))) (Some #x"61")) (panic "mid"))))))
                                                (big 4611686018427387903)
                                                (body (fn (s) (let ((out (ref #x"")) (lines (ref (Nil))))
                                                  (let ((r (internal.send-body (internal.mem-io 0 4611686018427387903 false false false (Nil) out lines) internal.no-request s)))
                                                    (Pair r (ref-get out))))))
                                                (abort (Cons "abort GET /: eval.panic: mid" (Nil))))
  (all (fn (x) x)
    (Cons (eq (send false big (ok unit)) (Pair true (Pair #x"61" (Nil))))
    (Cons (eq (send true big (ok unit)) (Pair true (Pair (string->bytes "1\r\na\r\n0\r\n\r\n") (Nil))))
    (Cons (eq (send false big (bad unit)) (Pair false (Pair #x"61" abort)))
    (Cons (eq (send true big (bad unit)) (Pair false (Pair (string->bytes "1\r\na\r\n") abort)))
    (Cons (eq (send false 0 (ok unit)) (Pair false (Pair #x"" (Nil))))
    (Cons (eq (body (internal.SendRaw (ok unit))) (Pair false #x"61"))
    (Cons (eq (body (internal.SendChunked (ok unit))) (Pair true (string->bytes "1\r\na\r\n0\r\n\r\n")))
    (Nil))))))))))))

; A connection that closes once a request has begun lingers (io's linger, a lingering close) as
; it ends: after a refusal (a 400, a 413 whose body was never read), a response with Connection:
; close, a fault mid-stream; a quiet close between requests does not linger.
(law internal.closing-lingers (fn () (let ((run (fn (ss) (match (internal.run-io server-defaults 0 4611686018427387903 true false false (internal.gots ss) internal.streamer) ((Pair _ lines) lines)))))
  (all (fn (x) x)
    (Cons (eq (run (Cons "GET / HTTP/1.1\r\n\r\n" (Nil))) (Cons "idle" (Cons "idle read" (Cons "linger" (Nil)))))
    (Cons (eq (run (Cons "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 99999999\r\n\r\nabc" (Nil))) (Cons "idle" (Cons "idle read" (Cons "linger" (Nil)))))
    (Cons (eq (run (Cons "GET /a HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n" (Nil))) (Cons "idle" (Cons "idle read" (Cons "busy" (Cons "busy" (Cons "linger" (Nil)))))))
    (Cons (eq (run (Cons (internal.get-text "/f") (Nil))) (Cons "idle" (Cons "idle read" (Cons "busy" (Cons "busy" (Cons "abort GET /f: eval.panic: mid" (Cons "linger" (Nil))))))))
    (Cons (eq (run (Cons (internal.get-text "/a") (Nil))) (Cons "idle" (Cons "idle read" (Cons "busy" (Cons "busy" (Cons "idle" (Cons "idle read" (Nil))))))))
    (Cons (eq (run (Nil)) (Cons "idle" (Cons "idle read" (Nil))))
    (Nil)))))))))))

; A body read in many pieces marks the connection busy once, when its head is in (and again once
; the handler has answered), not at every read; a head in two pieces is
; not in flight before its end.
(law internal.a-body-marks-busy-once (fn () (let ((run (fn (ss) (internal.run-io server-defaults 0 4611686018427387903 true false false (internal.gots ss) internal.body-length))))
  (all (fn (x) x)
    (Cons (eq (run (Cons "POST /e HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\n" (Cons "a" (Cons "b" (Cons "c" (Nil))))))
              (Pair (internal.expect-text 200 "3" false)
                    (Cons "idle" (Cons "idle read" (Cons "busy" (Cons "read" (Cons "read" (Cons "read" (Cons "busy" (Cons "idle" (Cons "idle read" (Nil))))))))))))
    (Cons (eq (run (Cons "POST /e HTTP/1.1\r\nHo" (Cons "st: h\r\nContent-Length: 2\r\n\r\n" (Cons "a" (Cons "b" (Nil))))))
              (Pair (internal.expect-text 200 "2" false)
                    (Cons "idle" (Cons "idle read" (Cons "read" (Cons "busy" (Cons "read" (Cons "read" (Cons "busy" (Cons "idle" (Cons "idle read" (Nil))))))))))))
    (Nil)))))))

; ---------------------------------------------------------------- http-test laws

; Test-only: the status internal.sample-server-response gives for n: 200 .. 599 but not 204 or
; 304 (which have no body), as N4's internal.sample-response.
(def internal.sample-status (fn (n) (let ((c (+ 200 (internal.below n 400)))) (if (eq c 204) 200 (if (eq c 304) 200 c)))))
; Test-only: a response from generated values: status internal.sample-status, at most 4 headers
; named X- and a token with clean values between < and >, and body as a Full body or, when
; chunked, a Chunks body of its pieces cut by cuts (internal.cut-into).
(def internal.sample-server-response (fn (cuts body hs n chunked)
  (SrvResponse (internal.sample-status n)
    (map (fn (p) (match p ((Pair k v) (Pair (string-append "X-" (internal.as-token k)) (string-append "<" (string-append (internal.as-value v) ">")))))) (take 4 hs))
    (if chunked (BodyChunks (internal.pieces (internal.cut-into body cuts))) (BodyFull body)))))
; Test-only: whether the headers a client read, hs2, are hs once the framing and Connection
; headers the server adds are taken out.
(def internal.headers-kept (fn (hs hs2) (eq (internal.without internal.framing-names hs2) hs)))

; What http-test writes is one whole response N4's client reads back to the handler's status,
; headers (with the server's framing) and body, Full or chunked; for HEAD, without the body.
(law internal.http-test-is-well-formed (fn (n hs body cuts chunked head)
  (let ((method (if head "HEAD" "GET")) (body2 (if head #x"" body))
        (want (resp-headers (internal.sample-server-response cuts body hs n chunked))))
    (match (internal.client-reads-full method (http-test (make-request method "/" (Nil) #x"")
                                                         (fn (req) (internal.sample-server-response cuts body hs n chunked))))
      ((Some (HttpResponse s _ hs2 b)) (if (eq s (internal.sample-status n)) (if (eq b body2) (internal.headers-kept want hs2) false) false))
      ((None) false)))))

; Any status and any header text give a response a client can read (plan A12: what the server
; cannot write as it is becomes a 500).
(law internal.any-response-is-well-formed (fn (n k v)
  (match (internal.client-reads "GET" (http-test (make-request "GET" "/" (Nil) #x"") (fn (req) (SrvResponse n (Cons (Pair k v) (Nil)) (BodyFull #x"61")))))
    ((Some _) true)
    ((None) false))))

; Pipelined requests are answered as each would be alone.
(law internal.pipelined-is-sequential (fn (w v) (let ((a (internal.word w)) (b (internal.word v)))
  (eq (http-test-raw (internal.two-requests a b) internal.echo)
      (bytes-append (http-test (make-request "GET" (string-append "/" a) (Cons (Pair "Host" "h") (Nil)) #x"") internal.echo)
                    (http-test (make-request "GET" (string-append "/" b) (Cons (Pair "Host" "h") (Nil)) #x"") internal.echo))))))

; http-test runs a router's handler as the server would.
(law internal.http-test-runs-the-router (fn (w) (let ((s (internal.word w)))
  (eq (internal.client-reads "GET" (http-test (make-request "GET" (string-append "/u/" s) (Nil) #x"")
         (router-handler (routes (Cons (route-get "/u/:id" (fn (req) (ok (unwrap-or "" (req-param "id" req))))) (Nil))))))
      (Some (Pair 200 (string->bytes s)))))))

; internal.wrap-is-associative, with http-test's bytes compared.
(law internal.wrap-is-associative-under-http-test (fn (a b c w) (let ((req (make-request "GET" (string-append "/" (internal.word w)) (Nil) #x"")))
  (eq (http-test req ((wrap (wrap (internal.add a) (internal.add b)) (internal.add c)) internal.echo))
      (http-test req ((wrap (internal.add a) (wrap (internal.add b) (internal.add c))) internal.echo))))))
