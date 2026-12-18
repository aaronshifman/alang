(namespace http.internal)
(spec plan : (forall (e)
               (-> Bool ServerRequest (ServerResponse e) (! [exn] (Plan e))))
  (prop examples
    (fn ()
      (let ((get1 (req-v "GET" 1 (Nil)))
            (get0 (req-v "GET" 0 (Nil)))
            (get0k (req-v "GET" 0 conn-keep))
            (head1 (req-v "HEAD" 1 (Nil)))
            (chunks (stream 200 "x/y" (fn () (None))))
            (see (fn (stop req resp) (plan-seen (plan stop req resp))))
            (h500
              "HTTP/1.1 500 Internal Server Error\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 21\r\n\r\n")
            (b500 (Pair "bytes" (string->bytes "Internal Server Error"))))
        (all (fn (x) x)
          (Cons
            (eq (see false get1 (text 201 "hi"))
              (Pair
                "HTTP/1.1 201 Created\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\n\r\n"
                (Pair (Pair "bytes" #x"6869") true)))
            (Cons
              (eq (see true get1 (text 200 "hi"))
                (Pair
                  "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\nConnection: close\r\n\r\n"
                  (Pair (Pair "bytes" #x"6869") false)))
              (Cons
                (eq (see false get0 (text 200 "hi"))
                  (Pair
                    "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\nConnection: close\r\n\r\n"
                    (Pair (Pair "bytes" #x"6869") false)))
                (Cons
                  (eq (see false get0k (text 200 "hi"))
                    (Pair
                      "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\n"
                      (Pair (Pair "bytes" #x"6869") true)))
                  (Cons
                    (eq (see false get1 (stream 200 "x/y" ab))
                      (Pair
                        "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n"
                        (Pair (Pair "chunked" #x"6162") true)))
                    (Cons
                      (eq (see false get0k (stream 200 "x/y" ab))
                        (Pair
                          "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nConnection: close\r\n\r\n"
                          (Pair (Pair "raw" #x"6162") false)))
                      (Cons
                        (eq (see false get0 chunks)
                          (Pair
                            "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nConnection: close\r\n\r\n"
                            (Pair (Pair "raw" #x"") false)))
                        (Cons
                          (eq (see false head1 (text 200 "hi"))
                            (Pair
                              "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\n\r\n"
                              (Pair (Pair "none" #x"") true)))
                          (Cons
                            (eq
                              (see false
                                head1
                                (stream 200 "x/y" (fn () (panic "called"))))
                              (Pair
                                "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n"
                                (Pair (Pair "none" #x"") true)))
                            (Cons
                              (eq (see false get1 (text 204 "hi"))
                                (Pair
                                  "HTTP/1.1 204 No Content\r\nContent-Type: text/plain; charset=utf-8\r\n\r\n"
                                  (Pair (Pair "none" #x"") true)))
                              (Cons
                                (eq
                                  (see false
                                    get1
                                    (with-header "ETag" "x" (status 304)))
                                  (Pair
                                    "HTTP/1.1 304 Not Modified\r\nETag: x\r\n\r\n"
                                    (Pair (Pair "none" #x"") true)))
                                (Cons
                                  (eq (see false get1 (status 101))
                                    (Pair h500 (Pair b500 true)))
                                  (Cons
                                    (eq
                                      (see false
                                        get1
                                        (stream 204
                                          "x/y"
                                          (fn () (panic "called"))))
                                      (Pair
                                        "HTTP/1.1 204 No Content\r\nContent-Type: x/y\r\n\r\n"
                                        (Pair (Pair "none" #x"") true)))
                                    (Cons
                                      (eq
                                        (see false
                                          get1
                                          (SrvResponse 200
                                            (Cons (Pair "content-length" "9")
                                              (Cons (Pair "X" "1")
                                                (Cons
                                                  (Pair "Transfer-Encoding"
                                                    "gzip")
                                                  (Cons
                                                    (Pair "CONNECTION"
                                                      "upgrade")
                                                    (Nil)))))
                                            (BodyFull #x"61")))
                                        (Pair
                                          "HTTP/1.1 200 OK\r\nX: 1\r\nContent-Length: 1\r\n\r\n"
                                          (Pair (Pair "bytes" #x"61") true)))
                                      (Cons
                                        (eq
                                          (see false
                                            get1
                                            (SrvResponse 200
                                              (Cons (Pair "X" "a\r\nY: 1")
                                                (Nil))
                                              (BodyFull #x"61")))
                                          (Pair h500 (Pair b500 true)))
                                        (Cons
                                          (eq
                                            (see false
                                              get1
                                              (bytes 200 "a\nb" #x"61"))
                                            (Pair h500 (Pair b500 true)))
                                          (Cons
                                            (eq (see false get1 (status 99))
                                              (Pair h500 (Pair b500 true)))
                                            (Cons
                                              (eq (see false get1 (status 600))
                                                (Pair h500 (Pair b500 true)))
                                              (Cons
                                                (eq
                                                  (see false head1 (status 600))
                                                  (Pair h500
                                                    (Pair (Pair "none" #x"")
                                                      true)))
                                                (Cons
                                                  (eq
                                                    (see false
                                                      get1
                                                      (status 299))
                                                    (Pair
                                                      "HTTP/1.1 299 \r\nContent-Length: 0\r\n\r\n"
                                                      (Pair (Pair "none" #x"")
                                                        true)))
                                                  (Cons
                                                    (eq
                                                      (see false
                                                        get1
                                                        (status 100))
                                                      (Pair h500
                                                        (Pair b500 true)))
                                                    (Cons
                                                      (eq
                                                        (see false
                                                          get1
                                                          (SrvResponse 200
                                                            (Cons
                                                              (Pair "Connection"
                                                                "close")
                                                              (Cons
                                                                (Pair "X" "\n")
                                                                (Nil)))
                                                            (BodyFull #x"")))
                                                        (Pair h500
                                                          (Pair b500 true)))
                                                      (Cons
                                                        (eq
                                                          (see false
                                                            (req-v "HEAD"
                                                              0
                                                              conn-keep)
                                                            (stream 200
                                                              "x/y"
                                                              (fn ()
                                                                (panic
                                                                  "called"))))
                                                          (Pair
                                                            "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nConnection: keep-alive\r\n\r\n"
                                                            (Pair
                                                              (Pair "none" #x"")
                                                              true)))
                                                        (Cons
                                                          (eq
                                                            (see false
                                                              get0k
                                                              (stream 204
                                                                "x/y"
                                                                (fn ()
                                                                  (panic
                                                                    "called"))))
                                                            (Pair
                                                              "HTTP/1.1 204 No Content\r\nContent-Type: x/y\r\nConnection: keep-alive\r\n\r\n"
                                                              (Pair
                                                                (Pair "none"
                                                                  #x"")
                                                                true)))
                                                          (Cons
                                                            (eq
                                                              (see false
                                                                get0
                                                                (stream 304
                                                                  "x/y"
                                                                  (fn ()
                                                                    (panic
                                                                      "called"))))
                                                              (Pair
                                                                "HTTP/1.1 304 Not Modified\r\nContent-Type: x/y\r\nConnection: close\r\n\r\n"
                                                                (Pair
                                                                  (Pair "none"
                                                                    #x"")
                                                                  false)))
                                                            (Nil))))))))))))))))))))))))))))))
  (prop full
    (fn (b)
      (eq (plan-seen (plan false (req-v "GET" 1 (Nil)) (bytes 200 "a/b" b)))
        (Pair
          (string-append
            "HTTP/1.1 200 OK\r\nContent-Type: a/b\r\nContent-Length: "
            (string-append (from-int (bytes-length b)) "\r\n\r\n"))
          (Pair (if (eq (bytes-length b) 0) (Pair "none" #x"") (Pair "bytes" b))
            true))))))
