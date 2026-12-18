(namespace http.internal)
(def req-limit-examples
  (fn (pr split)
    (let ((ok (fn (s want) (req-parses pr split 64 10 s want)))
          (pad (fn (k) (repeat k "a")))
          (chunked
            (fn (s)
              (string-append
                "POST / HTTP/1.1\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n"
                s)))
          (posted
            (fn (body)
              (ReqDone
                (srv "POST" "/" "" (append host-h internal.chunked) body 1)
                #x""))))
      (Cons
        (ok
          (string-append "GET / HTTP/1.1\r\nHost: h\r\nX: "
            (string-append (pad 32) "\r\n\r\n"))
          (ReqDone
            (srv "GET"
              "/"
              ""
              (Cons (Pair "Host" "h") (Cons (Pair "X" (pad 32)) (Nil)))
              #x""
              1)
            #x""))
        (Cons
          (ok
            (string-append "GET / HTTP/1.1\r\nHost: h\r\nX: "
              (string-append (pad 33) "\r\n\r\n"))
            (ReqBad 431 "head too large"))
          (Cons
            (ok
              (string-append "GET / HTTP/1.1\nHost: h\nX: "
                (string-append (pad 36) "\n\n"))
              (ReqDone
                (srv "GET"
                  "/"
                  ""
                  (Cons (Pair "Host" "h") (Cons (Pair "X" (pad 36)) (Nil)))
                  #x""
                  1)
                #x""))
            (Cons
              (ok
                (string-append "GET / HTTP/1.1\nHost: h\nX: "
                  (string-append (pad 37) "\n\n"))
                (ReqBad 431 "head too large"))
              (Cons
                (ok (string-append "GET / HTTP/1.1\r\nHost: h\r\nX: " (pad 36))
                  (ReqBad 431 "head too large"))
                (Cons
                  (ok "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 11\r\n\r\n"
                    (ReqBad 413 "body too large"))
                  (Cons
                    (ok
                      "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 10\r\n\r\n0123456789"
                      (ReqDone
                        (srv "POST"
                          "/"
                          ""
                          (Cons (Pair "Host" "h") (cl "10"))
                          (string->bytes "0123456789")
                          1)
                        #x""))
                    (Cons
                      (ok (chunked "a\r\n0123456789\r\n0\r\n\r\n")
                        (posted (string->bytes "0123456789")))
                      (Cons
                        (ok (chunked "b\r\n01234567890\r\n0\r\n\r\n")
                          (ReqBad 413 "body too large"))
                        (Cons
                          (ok (chunked "6\r\n012345\r\n5\r\n01234\r\n0\r\n\r\n")
                            (ReqBad 413 "body too large"))
                          (Cons
                            (ok (chunked (repeat 64 "0"))
                              (ReqBad 400 "bad chunk size"))
                            (Cons
                              (ok
                                (chunked
                                  (string-append (repeat 62 "0") "\r\n\r\n"))
                                (posted #x""))
                              (Cons
                                (ok
                                  (chunked
                                    (string-append "0\r\nX: "
                                      (string-append (pad 58) "\r\n\r\n")))
                                  (ReqBad 400 "trailers too large"))
                                (Cons
                                  (ok
                                    (chunked
                                      (string-append "0\r\nX: "
                                        (string-append (pad 57) "\r\n\r\n")))
                                    (posted #x""))
                                  (Cons
                                    (req-parses pr
                                      split
                                      -5
                                      -5
                                      "GET / HTTP/1.1\r\nHost: h\r\n\r\n"
                                      (ReqBad 431 "head too large"))
                                    (Cons
                                      (ok
                                        (string-append (repeat 2 "\r\n")
                                          (string-append
                                            "GET / HTTP/1.1\r\nHost: h\r\nX: "
                                            (string-append (pad 28)
                                              "\r\n\r\n")))
                                        (ReqDone
                                          (srv "GET"
                                            "/"
                                            ""
                                            (Cons (Pair "Host" "h")
                                              (Cons (Pair "X" (pad 28)) (Nil)))
                                            #x""
                                            1)
                                          #x""))
                                      (Cons
                                        (ok
                                          (string-append (repeat 2 "\r\n")
                                            (string-append
                                              "GET / HTTP/1.1\r\nHost: h\r\nX: "
                                              (string-append (pad 29)
                                                "\r\n\r\n")))
                                          (ReqBad 431 "head too large"))
                                        (Cons (ok (repeat 31 "\r\n") (ReqEof))
                                          (Cons
                                            (ok (repeat 33 "\r\n")
                                              (ReqBad 431 "head too large"))
                                            (Cons
                                              (req-parses pr
                                                split
                                                999
                                                -5
                                                "POST / HTTP/1.1\r\nHost: h\r\nContent-Length: 1\r\n\r\na"
                                                (ReqBad 413 "body too large"))
                                              (Nil))))))))))))))))))))))))
