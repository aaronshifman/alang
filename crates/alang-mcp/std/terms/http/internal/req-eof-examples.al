(namespace http.internal)
(def req-eof-examples
  (fn (pr split)
    (let ((ok (fn (s want) (req-parses pr split 999 99 s want)))
          (early (ReqBad 400 "connection closed early")))
      (Cons (eq (pr #x"" (request-parser 99 99)) (ReqEof))
        (Cons (ok "GET /" early)
          (Cons (ok "\r\n" (ReqEof))
            (Cons (ok "\r\n\n" (ReqEof))
              (Cons (ok "\r\nGET" early)
                (Cons (ok "GET / HTTP/1.1\r\n" early)
                  (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\n" early)
                    (Cons
                      (ok
                        "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 3\r\n\r\nab"
                        early)
                      (Cons
                        (ok
                          "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n"
                          early)
                        (Nil)))))))))))))
