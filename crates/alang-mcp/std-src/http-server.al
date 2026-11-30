; std.http, the server's pure core: an incremental HTTP/1.1 request parser, a response head
; printer, and the request and response types handlers see, with their builders and accessors.
; Nothing here does io. It shares the client's line cutting, header reading and body
; framing (http.al's internal.cut-line, internal.header and internal.body-step). The specs cover
; the exported terms and the helpers; internal.req-step, internal.req-head and internal.req-run
; are mutated under the laws at the end (the std gate's LAW_TARGETS).
(namespace std.http)
(use std.list)
(use std.option)
(use std.string)
(use std.int)
(use std.net)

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

; The request line l and the header lines hls as the request, with an empty body, and its
; framing, with max-body mx; or (Pair status reason): the request line (internal.request-line),
; the target (internal.request-target), each header line (internal.header; obs-fold is refused,
; as a line starting with a space or tab has no name), exactly one Host field for HTTP/1.1 and
; at most one for HTTP/1.0 (counted as internal.fields counts them, so "Host: a, b" is two), no
; Transfer-Encoding on HTTP/1.0 (RFC 9112 §6.1: "bad framing"), then the framing
; (internal.req-framing). An absolute-form target's authority replaces the Host header's value,
; in its place and under its name as received (RFC 9112 §3.2.2: the server ignores the Host it
; received), or is added as a last header "Host" to an HTTP/1.0 request that sent none.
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
                ((Ok fr) (let ((hs2 (match auth
                                      ((None) hs)
                                      ((Some a) (if (eq hosts 0) (append hs (Cons (Pair "Host" a) (Nil)))
                                                  (map (fn (h) (if (is-some (nth 0 (internal.fields (Cons h (Nil)) "host"))) (match h ((Pair k _) (Pair k a))) h)) hs))))))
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
; until it gives None (at most 1000 calls).
(def internal.body-bytes (fn (r) (match r ((SrvResponse _ _ body) (match body
  ((BodyFull b) b)
  ((BodyChunks f) (match (fold (fn (acc i) (match acc ((Pair done b) (if done acc (match (f unit) ((None) (Pair true b)) ((Some x) (Pair false (bytes-append b x))))))))
                               (Pair false #x"") (range 0 1000))
                    ((Pair _ b) b))))))))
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
  (SrvResponse code (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil)) (BodyFull (string->bytes s)))))

(spec html : (forall (e) (-> Int String (! [] (ServerResponse e))))
  (prop page (fn (c s) (internal.resp-is (html c s) c (internal.text-type "text/html") (string->bytes s))))
  (prop examples (fn () (internal.resp-is (html 200 "<p>") 200 (Cons (Pair "Content-Type" "text/html; charset=utf-8") (Nil)) #x"3c703e"))))
(def html : (forall (e) (-> Int String (! [] (ServerResponse e)))) (fn (code s)
  (SrvResponse code (Cons (Pair "Content-Type" "text/html; charset=utf-8") (Nil)) (BodyFull (string->bytes s)))))

(spec ok : (forall (e) (-> String (! [] (ServerResponse e))))
  (prop text-200 (fn (s) (internal.resp-is (ok s) 200 (internal.text-type "text/plain") (string->bytes s)))))
(def ok : (forall (e) (-> String (! [] (ServerResponse e)))) (fn (s) (text 200 s)))

(spec not-found : (forall (e) (ServerResponse e))
  (prop examples (fn () (internal.resp-is not-found 404 (internal.text-type "text/plain") (string->bytes "Not Found")))))
(def not-found : (forall (e) (ServerResponse e))
  (SrvResponse 404 (Cons (Pair "Content-Type" "text/plain; charset=utf-8") (Nil)) (BodyFull #x"4e6f7420466f756e64")))

(spec bytes : (forall (e) (-> Int String Bytes (! [] (ServerResponse e))))
  (prop typed (fn (c t b) (internal.resp-is (bytes c t b) c (Cons (Pair "Content-Type" t) (Nil)) b))))
(def bytes : (forall (e) (-> Int String Bytes (! [] (ServerResponse e)))) (fn (code ctype b)
  (SrvResponse code (Cons (Pair "Content-Type" ctype) (Nil)) (BodyFull b))))

; A spec's properties see e at [], so their producers are pure; internal.stream-pieces (a law)
; gives stream a producer that keeps its place in a Ref.
(spec stream : (forall (e) (-> Int String (-> Unit (! [div exn | e] (Option Bytes))) (! [] (ServerResponse e))))
  (prop empty (fn (c t) (internal.resp-is (stream c t (fn () (None))) c (Cons (Pair "Content-Type" t) (Nil)) #x"")))
  (prop examples (fn () (internal.resp-is (stream 200 "text/event-stream" (fn () (None))) 200 (Cons (Pair "Content-Type" "text/event-stream") (Nil)) #x""))))
(def stream : (forall (e) (-> Int String (-> Unit (! [div exn | e] (Option Bytes))) (! [] (ServerResponse e)))) (fn (code ctype producer)
  (SrvResponse code (Cons (Pair "Content-Type" ctype) (Nil)) (BodyChunks producer))))

; The redirect statuses.
(def internal.redirects (Cons 301 (Cons 302 (Cons 303 (Cons 307 (Cons 308 (Nil)))))))

(spec redirect : (forall (e) (-> Int String (! [exn] (ServerResponse e))))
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
      (Cons (eq (catch-fault (fn () (req-method (make-request "GET" "x" (Nil) #x"")))) (Err (Pair "eval.panic" "make-request: bad request target: x")))
      (Cons (bad "GET" "") (Cons (bad "GET" "x") (Cons (bad "GET" "*") (Cons (bad "GET" "/a#b")
      (Cons (bad "GET" "ftp://x/") (Cons (bad "CONNECT" "h:443")
      (Nil)))))))))))))))))))))
; (make-request method target headers body): a request as the server would read it, to test a
; handler with. The target is split as parse-request splits it (internal.request-target; one it
; refuses panics); an absolute-form target's authority replaces the values of the Host headers,
; or is appended as "Host" when there are none; other headers are kept as given. The peer is
; (Pair "127.0.0.1" 0), the version HTTP/1.1 (minor 1), no params.
(def make-request : (-> String String (List (Pair String String)) Bytes (! [exn] ServerRequest)) (fn (method target headers body)
  (match (internal.request-target method target)
    ((Err _) (panic (string-append "make-request: bad request target: " target)))
    ((Ok (Pair auth (Pair path q)))
      (let ((host? (fn (h) (match h ((Pair k _) (eq (internal.lower k) "host"))))))
        (SrvRequest method path q (internal.query-pairs q)
          (match auth
            ((None) headers)
            ((Some a) (if (any host? headers) (map (fn (h) (if (host? h) (match h ((Pair k _) (Pair k a))) h)) headers)
                        (append headers (Cons (Pair "Host" a) (Nil))))))
          body (Pair "127.0.0.1" 0) 1 (Nil)))))))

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
  (Nil))))))))))))))))))))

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
