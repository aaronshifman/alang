; std.http, effect style (N7b, spec §5): a handler written as a body that performs Respond
; operations, which http-handler turns into a core ServerResponse. The head (status, headers) is
; buffered until the first write; the body then streams as a Chunks body whose producer resumes
; it up to its next write, or, if it never writes, is an empty Full body. The internals and laws
; are named internal.respond-* (targeted adequacy, plan B11).
(namespace std.http)
(use std.list)
(use std.option)
(use std.string)

; ---------------------------------------------------------------- the effect

(effect Respond
  (set-status : (-> Int Unit))
  (set-header : (-> String String Unit))
  (write : (-> Bytes Unit))
  (finish : (-> Unit)))

; Where a Respond body is: ended (returned or finished), or stopped at a write of these bytes,
; with the rest of it to run.
(data (internal.RespondStep e)
  (internal.RespondEnd)
  (internal.RespondPiece Bytes (-> Unit (! [div exn | e] (internal.RespondStep e)))))

; ---------------------------------------------------------------- specs

; Test-only: the plain handler that answers as internal.respond-script does: status c, the
; headers hs set in order with with-header, and the pieces xs as a Chunks body (none: an empty
; Full body).
(def internal.respond-plain (fn (c hs xs) (fn (req)
  (fold (fn (r p) (match p ((Pair k v) (with-header k v r))))
        (SrvResponse c (Nil) (match xs ((Nil) (BodyFull #x"")) (_ (BodyChunks (internal.pieces xs)))))
        hs))))
; Test-only: the body of an effect-style handler (give it to http-handler) that sets status c,
; then the headers hs in order, writes each of xs, then finishes when fin.
(def internal.respond-script (fn (c hs xs fin) (fn (req)
  (let ((u (set-status c))
        (u (fold (fn (u p) (match p ((Pair k v) (set-header k v)))) unit hs))
        (u (fold (fn (u b) (write b)) unit xs)))
    (if fin (finish) unit)))))
; Test-only: http-test of GET / (HEAD / when head) with app.
(def internal.respond-test (fn (head app) (http-test (make-request (if head "HEAD" "GET") "/" (Nil) #x"") app)))

(spec http-handler : (forall (e) (-> (-> ServerRequest (! [Respond div exn st | e] Unit)) (! [] (-> ServerRequest (! [div exn st | e] (ServerResponse [st | e]))))))
  ; No write: the buffered head and an empty Full body.
  (prop no-write (fn (n w) (let ((c (internal.sample-status n)) (v (internal.as-value w)))
    (eq (internal.respond-test false (http-handler (fn (req) (let ((u (set-status c))) (set-header "X-A" v)))))
        (internal.respond-test false (internal.respond-plain c (Cons (Pair "X-A" v) (Nil)) (Nil)))))))
  ; Writes: status 200 by default, then each write's bytes as a piece.
  (prop writes (fn (xs) (eq (internal.respond-test false (http-handler (fn (req) (fold (fn (u b) (write b)) unit xs))))
                            (internal.respond-test false (internal.respond-plain 200 (Nil) xs)))))
  (prop examples (fn () (let ((h1 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
                              (fault (fn (body) (catch-fault (fn () (resp-status ((http-handler body) (internal.get "/")))))))
                              (late (fn (body) (catch-fault (fn () (internal.body-bytes ((http-handler body) (internal.get "/"))))))))
    (all (fn (x) x)
      (Cons (eq (internal.respond-test false (http-handler (fn (req) unit))) (string->bytes "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"))
      (Cons (eq (internal.respond-test false (http-handler (fn (req) (write #x"")))) (string->bytes (string-append h1 "0\r\n\r\n")))
      (Cons (eq (internal.respond-test false (http-handler (fn (req) (let ((u (set-status 201)) (u (set-status 202))) (write #x"6162")))))
                (string->bytes "HTTP/1.1 202 Accepted\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nab\r\n0\r\n\r\n"))
      (Cons (eq (internal.respond-test false (http-handler (fn (req) (let ((u (set-header "x" "1")) (u (set-header "X" "2")) (u (finish))) (write #x"61")))))
                (string->bytes "HTTP/1.1 200 OK\r\nX: 2\r\nContent-Length: 0\r\n\r\n"))
      (Cons (eq (internal.respond-test false (http-handler (fn (req) (panic "early")))) (internal.expect-text 500 "Internal Server Error" false))
      (Cons (eq (fault (fn (req) (set-header "a b" "1"))) (Err (Pair "eval.panic" "set-header: the header name is not a token")))
      (Cons (eq (fault (fn (req) (set-header "X" "\r"))) (Err (Pair "eval.panic" "set-header: a control byte in the value of X")))
      ; http-handler returns at the first write: what follows runs only when the producer is
      ; pulled, and a set-status or set-header there faults.
      (Cons (eq (fault (fn (req) (let ((u (write #x""))) (set-status 1)))) (Ok 200))
      (Cons (eq (late (fn (req) (let ((u (write-text "a"))) (set-status 201))))
                (Err (Pair "eval.panic" "set-status: after the first write (the head has gone out)")))
      (Cons (eq (late (fn (req) (let ((u (write #x""))) (set-header "X" "1"))))
                (Err (Pair "eval.panic" "set-header: after the first write (the head has gone out)")))
      ; A producer call after one where the body faulted faults again; it does not resume the body.
      (Cons (eq (catch-fault (fn () (match ((http-handler (fn (req) (let ((u (write #x"61"))) (panic "late")))) (internal.get "/"))
                                      ((SrvResponse _ _ b) (match b
                                        ((BodyChunks f) (let ((u (f unit)) (u (catch-fault (fn () (f unit))))) (f unit)))
                                        (_ (None)))))))
                (Err (Pair "eval.panic" "http-handler: the body faulted on an earlier call")))
      (Nil)))))))))))))))))

(spec write-text : (-> String (! [Respond] Unit))
  (prop utf-8 (fn (s) (eq (internal.respond-test false (http-handler (fn (req) (write-text s))))
                          (internal.respond-test false (internal.respond-plain 200 (Nil) (Cons (string->bytes s) (Nil))))))))

; ---------------------------------------------------------------- the handler

; r with status c.
(def internal.respond-status : (forall (e) (-> Int (ServerResponse e) (! [] (ServerResponse e)))) (fn (c r)
  (match r ((SrvResponse _ hs b) (SrvResponse c hs b)))))

; r with body b.
(def internal.respond-body : (forall (e) (-> (Body e) (ServerResponse e) (! [] (ServerResponse e)))) (fn (b r)
  (match r ((SrvResponse c hs _) (SrvResponse c hs b)))))

; r with header k set to v as with-header sets it; a k that is not a token, or a v with a control
; byte other than tab, panics with set-header's message (the checks repeat with-header's only to
; give set-header's own messages).
(def internal.respond-header : (forall (e) (-> String String (ServerResponse e) (! [exn] (ServerResponse e)))) (fn (k v r)
  (if (internal.token? k)
    (if (internal.clean-value? v) (with-header k v r)
      (panic (string-append "set-header: a control byte in the value of " k)))
    (panic "set-header: the header name is not a token"))))

; The producer of a body stopped at its first write, of b, with next to run the rest: b on the
; first call; then each call runs the body to its next write (that write's bytes) or its end
; (None, and None again after that). A write's bytes go out before the body runs on (plan B5).
; While a call runs the body, rest holds a thunk that panics, so a call after one that faulted (or
; a call from inside the body) does not resume a spent continuation.
(def internal.respond-feed : (forall (e) (-> Bytes (-> Unit (! [div exn st | e] (internal.RespondStep [st | e]))) (! [st] (-> Unit (! [div exn st | e] (Option Bytes))))))
  (fn (b next)
    (let ((rest (ref (the (-> Unit (! [div exn st | e] (internal.RespondStep [st | e]))) (fn () (internal.RespondPiece b next))))))
      (fn () (let ((f (ref-get rest))
                   (u (ref-set! (fn () (panic "http-handler: the body faulted on an earlier call")) rest)))
        (match (f unit)
          ((internal.RespondEnd) (let ((u (ref-set! (fn () (internal.RespondEnd)) rest))) (None)))
          ((internal.RespondPiece x more) (let ((u (ref-set! more rest))) (Some x)))))))))

; (http-handler body): a handler that runs (body req) under a handler for Respond (plan B3–B9).
; Handlers are deep: set-status and set-header resume at once; write does not resume, so handle
; returns the piece with the rest of the body as (fn () (k unit)), and each later (k unit), run
; from the producer, runs the body to its next write, whose clause value it returns; finish drops k.
(def http-handler : (forall (e) (-> (-> ServerRequest (! [Respond div exn st | e] Unit)) (! [] (-> ServerRequest (! [div exn st | e] (ServerResponse [st | e]))))))
  (fn (body) (fn (req)
    (let ((head (ref (the (ServerResponse [st | e]) (status 200)))) (sent (ref false)))
      (match (handle (let ((u (body req))) (internal.RespondEnd))
               (set-status (c k) (if (ref-get sent) (panic "set-status: after the first write (the head has gone out)")
                                   (let ((u (ref-set! (internal.respond-status c (ref-get head)) head))) (k unit))))
               (set-header (n v k) (if (ref-get sent) (panic "set-header: after the first write (the head has gone out)")
                                     (let ((u (ref-set! (internal.respond-header n v (ref-get head)) head))) (k unit))))
               (write (b k) (let ((u (ref-set! true sent))) (internal.RespondPiece b (fn () (k unit)))))
               (finish (k) (internal.RespondEnd)))
        ((internal.RespondEnd) (ref-get head))
        ((internal.RespondPiece b next) (internal.respond-body (BodyChunks (internal.respond-feed b next)) (ref-get head))))))))

; (write-text s): (write (string->bytes s)).
(def write-text : (-> String (! [Respond] Unit)) (fn (s) (write (string->bytes s))))

; ---------------------------------------------------------------- laws

; Spec §5: an effect-style handler and its plain equivalent give the same bytes under http-test
; (GET and HEAD): status c, up to 4 generated headers set in order, the pieces xs written (none:
; an empty Full body), then, when fin, finish; and pipelined, under http-test-raw.
(law internal.respond-matches-plain (fn (n hs xs fin head w v)
  (let ((c (internal.sample-status n)) (h (resp-headers (internal.sample-server-response (Nil) #x"" hs 0 false))))
    (if (eq (internal.respond-test head (http-handler (internal.respond-script c h xs fin)))
            (internal.respond-test head (internal.respond-plain c h xs)))
      (let ((two (internal.two-requests (string-append "a" (internal.word w)) (string-append "b" (internal.word v)))))
        (eq (http-test-raw two (http-handler (internal.respond-script c h xs fin))) (http-test-raw two (internal.respond-plain c h xs))))
      false))))

; finish ends the body: nothing after it runs, and the response is what was written before it.
(law internal.respond-finish-ends-the-body (fn (xs ys) (let ((ran (ref 0)))
  (let ((out (internal.respond-test false (http-handler (fn (req) (let ((u (fold (fn (u b) (write b)) unit xs)) (u (finish)) (u (ref-set! 1 ran)))
                                                                    (fold (fn (u b) (write b)) unit ys)))))))
    (if (eq (ref-get ran) 0) (eq out (internal.respond-test false (internal.respond-plain 200 (Nil) xs))) false)))))

; Byte for byte on one connection (plan B3, B5, B9): the head of a late set-header or set-status
; has gone out, so the response is aborted after the first piece and logged once; a fault before
; the first write (a bad set-header among them) is a 500; HEAD, or a 204 or 304 status, runs the
; body to its first write only.
(law internal.respond-examples (fn () (let ((h1 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
                                            (run (fn (s app) (internal.run-conn (internal.gots (Cons s (Nil))) app)))
                                            (after (ref 0))
                                            (after204 (ref 0))
                                            (after304 (ref 0)))
  (all (fn (x) x)
    (Cons (eq (run (internal.get-text "/") (http-handler (fn (req) (let ((u (write #x"61"))) (set-header "X" "1")))))
              (Pair (string->bytes (string-append h1 "1\r\na\r\n")) (Cons "abort GET /: eval.panic: set-header: after the first write (the head has gone out)" (Nil))))
    (Cons (eq (run (internal.get-text "/") (http-handler (fn (req) (let ((u (write #x"61"))) (set-status 500)))))
              (Pair (string->bytes (string-append h1 "1\r\na\r\n")) (Cons "abort GET /: eval.panic: set-status: after the first write (the head has gone out)" (Nil))))
    (Cons (eq (run (internal.get-text "/") (http-handler (fn (req) (panic "early"))))
              (Pair (internal.expect-text 500 "Internal Server Error" false) (Cons "500 GET /: eval.panic: early" (Nil))))
    (Cons (eq (run (internal.get-text "/") (http-handler (fn (req) (set-header "a b" "1"))))
              (Pair (internal.expect-text 500 "Internal Server Error" false) (Cons "500 GET /: eval.panic: set-header: the header name is not a token" (Nil))))
    (Cons (eq (run (internal.get-text "/") (http-handler (fn (req) (set-header "X" "\r"))))
              (Pair (internal.expect-text 500 "Internal Server Error" false) (Cons "500 GET /: eval.panic: set-header: a control byte in the value of X" (Nil))))
    (Cons (let ((o (run "HEAD / HTTP/1.1\r\nHost: h\r\n\r\n" (http-handler (fn (req) (let ((u (write #x"61")) (u (ref-set! 1 after))) (write #x"62")))))))
            (eq (Pair o (ref-get after)) (Pair (Pair (string->bytes h1) (Nil)) 0)))
    (Cons (let ((o (run (internal.get-text "/") (http-handler (fn (req) (let ((u (set-status 204)) (u (write #x"61")) (u (ref-set! 1 after204))) (write #x"62")))))))
            (eq (Pair o (ref-get after204)) (Pair (Pair (string->bytes "HTTP/1.1 204 No Content\r\n\r\n") (Nil)) 0)))
    (Cons (let ((o (run (internal.get-text "/") (http-handler (fn (req) (let ((u (set-status 304)) (u (write #x"61")) (u (ref-set! 1 after304))) (write #x"62")))))))
            (eq (Pair o (ref-get after304)) (Pair (Pair (string->bytes "HTTP/1.1 304 Not Modified\r\n\r\n") (Nil)) 0)))
    (Nil)))))))))))))

; The producer itself (plan B5, B6): it gives a write's bytes before the body runs on (a body
; that panics after its first write still gives that piece); after finish, or the body's end, it
; gives None, and None again, and the rest of the body does not run; after a call where the body
; faulted, a call faults again rather than resume it.
(law internal.respond-producer-examples (fn () (let ((pull (fn (body n) (match ((http-handler body) (internal.get "/"))
                                                     ((SrvResponse _ _ b) (match b
                                                       ((BodyChunks f) (map (fn (i) (catch-fault (fn () (f unit)))) (range 0 n)))
                                                       (_ (Nil)))))))
                                                     (ran (ref 0)))
  (all (fn (x) x)
    (Cons (eq (pull (fn (req) (let ((u (write #x"61"))) (panic "late"))) 3)
              (Cons (Ok (Some #x"61")) (Cons (Err (Pair "eval.panic" "late"))
                (Cons (Err (Pair "eval.panic" "http-handler: the body faulted on an earlier call")) (Nil)))))
    (Cons (let ((o (pull (fn (req) (let ((u (write #x"61")) (u (write #x"62")) (u (finish)) (u (ref-set! 1 ran)))
                                     (write #x"63"))) 4)))
            (eq (Pair o (ref-get ran))
                (Pair (Cons (Ok (Some #x"61")) (Cons (Ok (Some #x"62")) (Cons (Ok (None)) (Cons (Ok (None)) (Nil))))) 0)))
    (Cons (eq (pull (fn (req) (write #x"61")) 3) (Cons (Ok (Some #x"61")) (Cons (Ok (None)) (Cons (Ok (None)) (Nil)))))
    (Nil))))))))

; timeout-each covers the body up to its first write: a body that sleeps before it is cut (504);
; one that sleeps after it streams every piece.
(law internal.respond-timeout-covers-the-head (fn () (let ((h (fn (before) (http-handler (fn (req) (let ((u (sleep before)) (u (write #x"61")) (u (sleep 50))) (write #x"62")))))))
  (all (fn (x) x)
    (Cons (eq (resp-status ((timeout-each 10 (h 50)) (internal.get "/"))) 504)
    (Cons (internal.resp-is ((timeout-each 10 (h 0)) (internal.get "/")) 200 (Nil) #x"6162")
    (Nil)))))))

; Effect-style and plain routes mix in one router, params included.
(law internal.respond-mixes-with-plain-routes (fn (w) (let ((s (string-append "w" (internal.word w))))
  (let ((r (router-handler (routes (Cons (route-get "/e/:x" (http-handler (fn (req) (write-text (unwrap-or "" (req-param "x" req))))))
                                   (Cons (route-get "/p/:x" (fn (req) (ok (unwrap-or "" (req-param "x" req))))) (Nil)))))))
    (eq (Pair (internal.client-reads "GET" (http-test (internal.get (string-append "/e/" s)) r))
              (internal.client-reads "GET" (http-test (internal.get (string-append "/p/" s)) r)))
        (Pair (Some (Pair 200 (string->bytes s))) (Some (Pair 200 (string->bytes s)))))))))

; A long stream: 250 writes (half of the ~500 a property's step budget allows) resume the body 250
; times without the stack or the continuation chain growing per piece; std_http_server.rs streams
; 20,000.
(law internal.respond-long-streams (fn () (let ((xs (map (fn (i) #x"61") (range 0 250))))
  (eq (internal.respond-test false (http-handler (fn (req) (fold (fn (u b) (write b)) unit xs))))
      (internal.respond-test false (internal.respond-plain 200 (Nil) xs))))))
