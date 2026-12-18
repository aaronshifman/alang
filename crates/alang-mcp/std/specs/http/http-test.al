(namespace http)
(spec http-test : (forall (e)
                    (-> ServerRequest
                      (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                      (! [st div exn async | e] Bytes)))
  (prop echo
    (fn (w)
      (let ((p (string-append "/" (word w))))
        (eq (http-test (internal.get p) echo) (expect-text 200 p false)))))
  (prop examples
    (fn ()
      (all (fn (x) x)
        (Cons
          (eq (http-test (internal.get "/a") boom)
            (expect-text 500 "Internal Server Error" false))
          (Cons
            (eq (http-test (internal.get "/a") (fn (req) (status 99)))
              (expect-text 500 "Internal Server Error" false))
            (Cons
              (eq (http-test (make-request "HEAD" "/ab" (Nil) #x"") echo)
                (string->bytes
                  "HTTP/1.1 200 OK\r\nContent-Type: text/plain; charset=utf-8\r\nContent-Length: 3\r\n\r\n"))
              (Cons
                (eq (http-test (make-request "GET" "/a" conn-close #x"") echo)
                  (expect-text 200 "/a" true))
                (Cons
                  (eq
                    (http-test (internal.get "/")
                      (fn (req) (stream 200 "x/y" (fn () (None)))))
                    (string->bytes
                      "HTTP/1.1 200 OK\r\nContent-Type: x/y\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"))
                  (Cons
                    (eq (http-test (internal.get "/") (fn (req) (status 204)))
                      (string->bytes "HTTP/1.1 204 No Content\r\n\r\n"))
                    (Nil)))))))))))
