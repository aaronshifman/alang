(namespace http)
(spec http-test-raw : (forall (e)
                        (-> Bytes
                          (-> ServerRequest
                            (! [div exn | e] (ServerResponse e)))
                          (! [st div exn async | e] Bytes)))
  (prop continue-with-body
    (fn (w)
      (let ((b (word w)))
        (eq
          (http-test-raw
            (string->bytes
              (string-append
                "POST /a HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: "
                (string-append (from-int (string-length b))
                  (string-append "\r\n\r\n" b))))
            body-length)
          (expect-text 200 (from-int (string-length b)) false)))))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons
          (eq
            (http-test-raw
              (string->bytes
                "POST /a HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n")
              body-length)
            (bytes-append (string->bytes "HTTP/1.1 100 Continue\r\n\r\n")
              (expect-error 400 "connection closed early")))
          (Cons (eq (http-test-raw #x"" echo) #x"")
            (Cons
              (eq (http-test-raw (string->bytes "GET /a HTTP/1.1\r\nHo") echo)
                (expect-error 400 "connection closed early"))
              (Cons
                (eq (http-test-raw (string->bytes "G") echo)
                  (expect-error 400 "connection closed early"))
                (Cons
                  (eq
                    (http-test-raw
                      (string->bytes
                        "GET /a HTTP/1.0\r\n\r\nGET /b HTTP/1.0\r\n\r\n")
                      echo)
                    (expect-text 200 "/a" true))
                  (Cons
                    (eq
                      (http-test-raw (string->bytes "GET / HTTP/1.1\r\n\r\n")
                        echo)
                      (expect-error 400 "missing or repeated host"))
                    (Cons
                      (eq (http-test-raw (one-request "/a") boom)
                        (expect-text 500 "Internal Server Error" false))
                      (Nil))))))))))))
