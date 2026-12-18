(namespace http)
(spec http-handler : (forall (e)
                       (-> (-> ServerRequest (! [Respond div exn st | e] Unit))
                         (! []
                           (-> ServerRequest
                             (! [div exn st | e] (ServerResponse [st | e]))))))
  (prop examples
    (fn ()
      (let ((h1 "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n")
            (fault
              (fn (body)
                (catch-fault
                  (fn ()
                    (resp-status ((http-handler body) (internal.get "/")))))))
            (late
              (fn (body)
                (catch-fault
                  (fn ()
                    (body-bytes ((http-handler body) (internal.get "/"))))))))
        (all (fn (x) x)
          (Cons
            (eq (respond-test false (http-handler (fn (req) unit)))
              (string->bytes "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"))
            (Cons
              (eq (respond-test false (http-handler (fn (req) (write #x""))))
                (string->bytes (string-append h1 "0\r\n\r\n")))
              (Cons
                (eq
                  (respond-test false
                    (http-handler
                      (fn (req)
                        (let ((u (set-status 201)) (u (set-status 202)))
                          (write #x"6162")))))
                  (string->bytes
                    "HTTP/1.1 202 Accepted\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nab\r\n0\r\n\r\n"))
                (Cons
                  (eq
                    (respond-test false
                      (http-handler
                        (fn (req)
                          (let ((u (set-header "x" "1"))
                                (u (set-header "X" "2"))
                                (u (finish)))
                            (write #x"61")))))
                    (string->bytes
                      "HTTP/1.1 200 OK\r\nX: 2\r\nContent-Length: 0\r\n\r\n"))
                  (Cons
                    (eq
                      (respond-test false
                        (http-handler (fn (req) (panic "early"))))
                      (expect-text 500 "Internal Server Error" false))
                    (Cons
                      (eq (fault (fn (req) (set-header "a b" "1")))
                        (Err
                          (Pair "eval.panic"
                            "set-header: the header name is not a token")))
                      (Cons
                        (eq (fault (fn (req) (set-header "X" "\r")))
                          (Err
                            (Pair "eval.panic"
                              "set-header: a control byte in the value of X")))
                        (Cons
                          (eq
                            (fault
                              (fn (req)
                                (let ((u (write #x""))) (set-status 1))))
                            (Ok 200))
                          (Cons
                            (eq
                              (late
                                (fn (req)
                                  (let ((u (write-text "a")))
                                    (set-status 201))))
                              (Err
                                (Pair "eval.panic"
                                  "set-status: after the first write (the head has gone out)")))
                            (Cons
                              (eq
                                (late
                                  (fn (req)
                                    (let ((u (write #x"")))
                                      (set-header "X" "1"))))
                                (Err
                                  (Pair "eval.panic"
                                    "set-header: after the first write (the head has gone out)")))
                              (Cons
                                (eq
                                  (catch-fault
                                    (fn ()
                                      (match ((http-handler
                                                (fn (req)
                                                  (let ((u (write #x"61")))
                                                    (panic "late"))))
                                               (internal.get "/"))
                                        ((SrvResponse _ _ b)
                                          (match b
                                            ((BodyChunks f)
                                              (let ((u (f unit))
                                                    (u
                                                      (catch-fault
                                                        (fn () (f unit)))))
                                                (f unit)))
                                            (_ (None)))))))
                                  (Err
                                    (Pair "eval.panic"
                                      "http-handler: the body faulted on an earlier call")))
                                (Nil))))))))))))))))
  (prop no-write
    (fn (n w)
      (let ((c (sample-status n)) (v (as-value w)))
        (eq
          (respond-test false
            (http-handler
              (fn (req) (let ((u (set-status c))) (set-header "X-A" v)))))
          (respond-test false
            (respond-plain c (Cons (Pair "X-A" v) (Nil)) (Nil)))))))
  (prop writes
    (fn (xs)
      (eq
        (respond-test false
          (http-handler (fn (req) (fold (fn (u b) (write b)) unit xs))))
        (respond-test false (respond-plain 200 (Nil) xs))))))
