(namespace http.internal)
(law stop-spares-requests-in-flight
  (fn ()
    (let ((run
            (fn (ss)
              (run-reads server-defaults false true (gots ss) body-length))))
      (all (fn (x) x)
        (Cons
          (eq
            (run
              (Cons "POST /e HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\na"
                (Cons "bc" (Nil))))
            (Pair (expect-text 200 "3" true) (Nil)))
          (Cons
            (eq
              (run
                (Cons
                  "POST /e HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n"
                  (Cons "abc" (Nil))))
              (Pair
                (bytes-append (string->bytes "HTTP/1.1 100 Continue\r\n\r\n")
                  (expect-text 200 "3" true))
                (Nil)))
            (Cons
              (eq
                (run
                  (Cons "GET /a HTTP/1.1\r\nHo" (Cons "st: h\r\n\r\n" (Nil))))
                (Pair (expect-error 400 "connection closed early") (Nil)))
              (Nil))))))))
