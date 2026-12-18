(namespace http.internal)
(def req-header-examples
  (fn (pr split)
    (let ((ok (fn (s want) (req-parses pr split 999 99 s want)))
          (bad (ReqBad 400 "bad header")))
      (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX: a\r\n b\r\n\r\n" bad)
        (Cons (ok "GET / HTTP/1.1\r\n Host: h\r\n\r\n" bad)
          (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX :1\r\n\r\n" bad)
            (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nnocolon\r\n\r\n" bad)
              (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX: a\rb\r\n\r\n" bad)
                (Cons (ok "GET / HTTP/1.1\r\nHost: h\r\nX\r\n\r\n" bad)
                  (Cons (ok "GET / HTTP/1.1\nHost: h\n\n" (get-h "/" ""))
                    (Cons
                      (ok
                        "GET / HTTP/1.1\r\nHost: h\r\nX:  a b \t\r\nY:\r\n\r\n"
                        (ReqDone
                          (srv "GET"
                            "/"
                            ""
                            (Cons (Pair "Host" "h")
                              (Cons (Pair "X" "a b")
                                (Cons (Pair "Y" "") (Nil))))
                            #x""
                            1)
                          #x""))
                      (Nil))))))))))))
