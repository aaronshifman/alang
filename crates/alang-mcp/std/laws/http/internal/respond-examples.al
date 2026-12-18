(namespace http.internal)
(law respond-examples
  (fn ()
    (let ((h1 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
          (run (fn (s app) (run-conn (gots (Cons s (Nil))) app)))
          (after (ref 0))
          (after204 (ref 0))
          (after304 (ref 0)))
      (all (fn (x) x)
        (Cons
          (eq
            (run (get-text "/")
              (http-handler
                (fn (req) (let ((u (write #x"61"))) (set-header "X" "1")))))
            (Pair (string->bytes (string-append h1 "1\r\na\r\n"))
              (Cons
                "abort GET /: eval.panic: set-header: after the first write (the head has gone out)"
                (Nil))))
          (Cons
            (eq
              (run (get-text "/")
                (http-handler
                  (fn (req) (let ((u (write #x"61"))) (set-status 500)))))
              (Pair (string->bytes (string-append h1 "1\r\na\r\n"))
                (Cons
                  "abort GET /: eval.panic: set-status: after the first write (the head has gone out)"
                  (Nil))))
            (Cons
              (eq (run (get-text "/") (http-handler (fn (req) (panic "early"))))
                (Pair (expect-text 500 "Internal Server Error" false)
                  (Cons "500 GET /: eval.panic: early" (Nil))))
              (Cons
                (eq
                  (run (get-text "/")
                    (http-handler (fn (req) (set-header "a b" "1"))))
                  (Pair (expect-text 500 "Internal Server Error" false)
                    (Cons
                      "500 GET /: eval.panic: set-header: the header name is not a token"
                      (Nil))))
                (Cons
                  (eq
                    (run (get-text "/")
                      (http-handler (fn (req) (set-header "X" "\r"))))
                    (Pair (expect-text 500 "Internal Server Error" false)
                      (Cons
                        "500 GET /: eval.panic: set-header: a control byte in the value of X"
                        (Nil))))
                  (Cons
                    (let ((o
                            (run "HEAD / HTTP/1.1\r\nHost: h\r\n\r\n"
                              (http-handler
                                (fn (req)
                                  (let ((u (write #x"61"))
                                        (u (ref-set! 1 after)))
                                    (write #x"62")))))))
                      (eq (Pair o (ref-get after))
                        (Pair (Pair (string->bytes h1) (Nil)) 0)))
                    (Cons
                      (let ((o
                              (run (get-text "/")
                                (http-handler
                                  (fn (req)
                                    (let ((u (set-status 204))
                                          (u (write #x"61"))
                                          (u (ref-set! 1 after204)))
                                      (write #x"62")))))))
                        (eq (Pair o (ref-get after204))
                          (Pair
                            (Pair
                              (string->bytes "HTTP/1.1 204 No Content\r\n\r\n")
                              (Nil))
                            0)))
                      (Cons
                        (let ((o
                                (run (get-text "/")
                                  (http-handler
                                    (fn (req)
                                      (let ((u (set-status 304))
                                            (u (write #x"61"))
                                            (u (ref-set! 1 after304)))
                                        (write #x"62")))))))
                          (eq (Pair o (ref-get after304))
                            (Pair
                              (Pair
                                (string->bytes
                                  "HTTP/1.1 304 Not Modified\r\n\r\n")
                                (Nil))
                              0)))
                        (Nil)))))))))))))
