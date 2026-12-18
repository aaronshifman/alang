(namespace http.internal)
(def req-line-examples
  (fn (pr split)
    (let ((ok (fn (s want) (req-parses pr split 999 99 s want)))
          (hh "\r\nHost: h\r\n\r\n"))
      (Cons (ok (string-append "GET / HTTP/1.1" hh) (get-h "/" ""))
        (Cons
          (ok (string-append "OPTIONS * HTTP/1.1" hh)
            (ReqDone (srv "OPTIONS" "*" "" host-h #x"" 1) #x""))
          (Cons
            (ok (string-append "GET http://x:8/a?b HTTP/1.1" hh)
              (ReqDone
                (srv "GET" "/a" "b" (Cons (Pair "Host" "x:8") (Nil)) #x"" 1)
                #x""))
            (Cons
              (ok (string-append "GET https://x/a HTTP/1.1" hh)
                (ReqDone
                  (srv "GET" "/a" "" (Cons (Pair "Host" "x") (Nil)) #x"" 1)
                  #x""))
              (Cons
                (ok (string-append "GET /a#b HTTP/1.1" hh)
                  (ReqBad 400 "bad request target"))
                (Cons
                  (ok (string-append "GET * HTTP/1.1" hh)
                    (ReqBad 400 "bad request target"))
                  (Cons
                    (ok (string-append "GET ftp://x/ HTTP/1.1" hh)
                      (ReqBad 400 "bad request target"))
                    (Cons
                      (ok (string-append "G@T / HTTP/1.1" hh)
                        (ReqBad 400 "bad request line"))
                      (Cons
                        (ok (string-append "GET  / HTTP/1.1" hh)
                          (ReqBad 400 "bad request line"))
                        (Cons
                          (ok (string-append "GET / HTTP/2.0" hh)
                            (ReqBad 505 "http version not supported"))
                          (Cons
                            (ok (string-append "GET / HTTP/1.9" hh)
                              (get-h "/" ""))
                            (Cons
                              (ok (string-append "GET / http/1.1" hh)
                                (ReqBad 400 "bad request line"))
                              (Cons
                                (ok (string-append "GET /a b HTTP/1.1" hh)
                                  (ReqBad 400 "bad request line"))
                                (Cons
                                  (ok "DELETE /x?y HTTP/1.0\r\n\r\n"
                                    (ReqDone
                                      (srv "DELETE" "/x" "y" (Nil) #x"" 0)
                                      #x""))
                                  (Cons
                                    (ok "\r\nGET / HTTP/1.1\r\nHost: h\r\n\r\n"
                                      (get-h "/" ""))
                                    (Cons
                                      (ok
                                        "\n\r\n\nGET / HTTP/1.1\r\nHost: h\r\n\r\n"
                                        (get-h "/" ""))
                                      (Nil))))))))))))))))))))
