(namespace http.internal)
(def req-framing-examples
  (fn (pr split)
    (let ((ok (fn (s want) (req-parses pr split 999 9 s want)))
          (post (fn (s) (string-append "POST / HTTP/1.1\r\nHost: h\r\n" s)))
          (posted
            (fn (hs body rest)
              (ReqDone (srv "POST" "/" "" (Cons (Pair "Host" "h") hs) body 1)
                rest)))
          (te chunked))
      (Cons
        (ok (post "Content-Length: 3\r\n\r\nabcde")
          (posted (cl "3") #x"616263" #x"6465"))
        (Cons
          (ok (post "Content-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n")
            (ReqBad 400 "bad framing"))
          (Cons
            (ok (post "Transfer-Encoding: chunked\r\nContent-Length: 3\r\n\r\n")
              (ReqBad 400 "bad framing"))
            (Cons
              (ok (post "Content-Length: 2\r\ncontent-length: 2\r\n\r\nab")
                (posted
                  (Cons (Pair "Content-Length" "2")
                    (Cons (Pair "content-length" "2") (Nil)))
                  #x"6162"
                  #x""))
              (Cons
                (ok (post "Content-Length: 1\r\nContent-Length: 2\r\n\r\nab")
                  (ReqBad 400 "bad framing"))
                (Cons
                  (ok (post "Content-Length: x\r\n\r\n")
                    (ReqBad 400 "bad framing"))
                  (Cons
                    (ok (post "Content-Length: 99999999999999999999\r\n\r\n")
                      (ReqBad 413 "body too large"))
                    (Cons
                      (ok (post "Transfer-Encoding: gzip\r\n\r\n")
                        (ReqBad 501 "unsupported transfer-encoding"))
                      (Cons
                        (ok
                          "POST / HTTP/1.0\r\nHost: h\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"
                          (ReqBad 400 "bad framing"))
                        (Cons
                          (ok
                            "POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\nContent-Length: 1\r\n\r\na"
                            (ReqBad 400 "bad framing"))
                          (Cons
                            (ok
                              "POST / HTTP/1.0\r\nTransfer-Encoding: gzip\r\n\r\n"
                              (ReqBad 400 "bad framing"))
                            (Cons
                              (ok
                                "POST / HTTP/1.0\r\ntransfer-encoding:\r\n\r\n"
                                (ReqBad 400 "bad framing"))
                              (Cons
                                (ok
                                  "POST / HTTP/1.0\r\nContent-Length: 1\r\n\r\na"
                                  (ReqDone (srv "POST" "/" "" (cl "1") #x"61" 0)
                                    #x""))
                                (Cons
                                  (ok
                                    (post
                                      "Transfer-Encoding: gzip, chunked\r\n\r\n1\r\na\r\n0\r\nT: 1\r\n\r\nz")
                                    (posted
                                      (Cons
                                        (Pair "Transfer-Encoding"
                                          "gzip, chunked")
                                        (Nil))
                                      #x"61"
                                      #x"7a"))
                                  (Cons
                                    (ok
                                      (post
                                        "Transfer-Encoding: chunked\r\n\r\n2;x=y\r\nab\r\n1\r\nc\r\n0\r\n\r\n")
                                      (posted te #x"616263" #x""))
                                    (Cons
                                      (ok
                                        (post
                                          "Transfer-Encoding: chunked\r\n\r\nzz\r\n")
                                        (ReqBad 400 "bad chunk size"))
                                      (Cons
                                        (ok
                                          (post
                                            "Transfer-Encoding: chunked\r\n\r\n1\r\naX")
                                          (ReqBad 400 "bad chunk"))
                                        (Cons
                                          (ok
                                            "GET / HTTP/1.1\r\nHost: h\r\n\r\nxyz"
                                            (ReqDone
                                              (srv "GET" "/" "" host-h #x"" 1)
                                              #x"78797a"))
                                          (Nil))))))))))))))))))))))
