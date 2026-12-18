(namespace http.internal)
(law connection-examples
  (fn ()
    (let ((get (gots (Cons (get-text "/a") (Nil)))))
      (all (fn (x) x)
        (Cons
          (eq (run-reads (server-opts 20 5 999 999 1) false false get echo)
            (Pair (expect-error 431 "head too large") (Nil)))
          (Cons
            (eq
              (run-reads (server-opts 999 5 999 999 1)
                false
                false
                (gots
                  (Cons
                    "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 6\r\n\r\n"
                    (Nil)))
                echo)
              (Pair (expect-error 413 "body too large") (Nil)))
            (Cons
              (eq
                (run-conn
                  (gots (Cons "HEAD /ab HTTP/1.1\r\nHost: h\r\n\r\n" (Nil)))
                  echo)
                (Pair
                  (string->bytes
                    "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 3\r\n\r\n")
                  (Nil)))
              (Cons
                (eq
                  (run-conn
                    (gots
                      (Cons
                        "GET /a HTTP/1.0\r\nConnection: keep-alive\r\n\r\nGET /b HTTP/1.0\r\n\r\n"
                        (Nil)))
                    echo)
                  (Pair
                    (bytes-append
                      (string->bytes
                        "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 2\r\nConnection: keep-alive\r\n\r\n/a")
                      (expect-text 200 "/b" true))
                    (Nil)))
                (Cons
                  (eq
                    (run-conn
                      (gots
                        (Cons
                          "GET /a HTTP/1.1\r\nHost: h\r\nConnection: close\r\n\r\n"
                          (Cons (get-text "/b") (Nil))))
                      echo)
                    (Pair (expect-text 200 "/a" true) (Nil)))
                  (Cons
                    (eq
                      (run-conn (gots (Cons "GET /a HTTP/1.1\r\nHo" (Nil)))
                        echo)
                      (Pair (expect-error 400 "connection closed early") (Nil)))
                    (Cons
                      (eq (run-conn (gots (Cons "\r\n" (Nil))) echo)
                        (Pair #x"" (Nil)))
                      (Cons (eq (run-conn (Nil) echo) (Pair #x"" (Nil)))
                        (Cons
                          (eq (run-reads server-defaults true false get echo)
                            (Pair #x"" (Nil)))
                          (Cons
                            (eq
                              (run-reads server-defaults
                                false
                                true
                                (append get get)
                                echo)
                              (Pair (expect-text 200 "/a" true) (Nil)))
                            (Cons
                              (eq
                                (run-conn
                                  (gots
                                    (Cons "GET / HTTP/2.0\r\nHost: h\r\n\r\n"
                                      (Nil)))
                                  echo)
                                (Pair
                                  (expect-error 505
                                    "http version not supported")
                                  (Nil)))
                              (Nil))))))))))))))))
