(namespace http.internal)
(def req-host-examples
  (fn (pr split)
    (let ((ok (fn (s want) (req-parses pr split 999 99 s want))))
      (Cons
        (ok "GET / HTTP/1.1\r\n\r\n" (ReqBad 400 "missing or repeated host"))
        (Cons
          (ok "GET / HTTP/1.1\r\nHost: h\r\nhost: h\r\n\r\n"
            (ReqBad 400 "missing or repeated host"))
          (Cons
            (ok "GET / HTTP/1.1\r\nHost-X: h\r\n\r\n"
              (ReqBad 400 "missing or repeated host"))
            (Cons
              (ok "GET / HTTP/1.0\r\n\r\n"
                (ReqDone (srv "GET" "/" "" (Nil) #x"" 0) #x""))
              (Cons
                (ok "GET / HTTP/1.0\r\nHost: a\r\nHOST: b\r\n\r\n"
                  (ReqBad 400 "missing or repeated host"))
                (Cons
                  (ok "GET / HTTP/1.0\r\nhost: a\r\n\r\n"
                    (ReqDone
                      (srv "GET" "/" "" (Cons (Pair "host" "a") (Nil)) #x"" 0)
                      #x""))
                  (Cons
                    (ok "GET / HTTP/1.1\r\nX: 1\r\nHOST: h\r\n\r\n"
                      (ReqDone
                        (srv "GET"
                          "/"
                          ""
                          (Cons (Pair "X" "1") (Cons (Pair "HOST" "h") (Nil)))
                          #x""
                          1)
                        #x""))
                    (Cons
                      (ok "GET / HTTP/1.1\r\nHost: a, b\r\n\r\n"
                        (ReqBad 400 "missing or repeated host"))
                      (Cons
                        (ok "GET http://x:8/a HTTP/1.1\r\nHost: other\r\n\r\n"
                          (ReqDone
                            (srv "GET"
                              "/a"
                              ""
                              (Cons (Pair "Host" "x:8") (Nil))
                              #x""
                              1)
                            #x""))
                        (Cons
                          (ok
                            "GET http://x/a HTTP/1.1\r\nX: 1\r\nhost: other\r\nY: 2\r\n\r\n"
                            (ReqDone
                              (srv "GET"
                                "/a"
                                ""
                                (Cons (Pair "X" "1")
                                  (Cons (Pair "host" "x")
                                    (Cons (Pair "Y" "2") (Nil))))
                                #x""
                                1)
                              #x""))
                          (Cons
                            (ok "GET /a HTTP/1.1\r\nHost: other\r\n\r\n"
                              (ReqDone
                                (srv "GET"
                                  "/a"
                                  ""
                                  (Cons (Pair "Host" "other") (Nil))
                                  #x""
                                  1)
                                #x""))
                            (Cons
                              (ok
                                "GET http://[::1]:8/ HTTP/1.1\r\nHost: other\r\n\r\n"
                                (ReqDone
                                  (srv "GET"
                                    "/"
                                    ""
                                    (Cons (Pair "Host" "[::1]:8") (Nil))
                                    #x""
                                    1)
                                  #x""))
                              (Cons
                                (ok "GET http://x/ HTTP/1.1\r\n\r\n"
                                  (ReqBad 400 "missing or repeated host"))
                                (Cons
                                  (ok
                                    "GET http://x/ HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n"
                                    (ReqBad 400 "missing or repeated host"))
                                  (Cons
                                    (ok
                                      "GET http://x:81/ HTTP/1.0\r\nX: 1\r\n\r\n"
                                      (ReqDone
                                        (srv "GET"
                                          "/"
                                          ""
                                          (Cons (Pair "X" "1")
                                            (Cons (Pair "Host" "x:81") (Nil)))
                                          #x""
                                          0)
                                        #x""))
                                    (Cons
                                      (ok
                                        "GET http://x/ HTTP/1.0\r\nhost: other\r\n\r\n"
                                        (ReqDone
                                          (srv "GET"
                                            "/"
                                            ""
                                            (Cons (Pair "host" "x") (Nil))
                                            #x""
                                            0)
                                          #x""))
                                      (Cons
                                        (ok
                                          "GET http://x/ HTTP/1.1\r\nHost:\r\n\r\n"
                                          (ReqDone
                                            (srv "GET"
                                              "/"
                                              ""
                                              (Cons (Pair "Host" "x") (Nil))
                                              #x""
                                              1)
                                            #x""))
                                        (Nil)))))))))))))))))))))
