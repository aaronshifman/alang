(namespace http.internal)
(def req-continue-examples
  (fn (pr split)
    (let ((pieces
            (fn (s)
              (let ((b (string->bytes s)))
                (if split (small-pieces b) (Cons b (Nil))))))
          (p (request-parser 999 9))
          (head
            (fn (v e cl)
              (string-append "POST / "
                (string-append v
                  (string-append "\r\nHost: h\r\nExpect: "
                    (string-append e
                      (string-append "\r\nContent-Length: "
                        (string-append cl "\r\n\r\n"))))))))
          (want
            (fn (v e minor)
              (ReqDone
                (srv "POST"
                  "/"
                  ""
                  (Cons (Pair "Host" "h") (Cons (Pair "Expect" e) (cl "3")))
                  #x"616263"
                  minor)
                #x""))))
      (Cons
        (match (feed-until pr (pieces (head "HTTP/1.1" "100-continue" "3")) p)
          ((ReqContinue q)
            (eq (feed-req pr (pieces "abc") q)
              (want "HTTP/1.1" "100-continue" 1)))
          (_ false))
        (Cons
          (match (feed-until pr (pieces (head "HTTP/1.1" "100-Continue" "3")) p)
            ((ReqContinue q)
              (eq (pr #x"" q) (ReqBad 400 "connection closed early")))
            (_ false))
          (Cons
            (eq
              (feed-until pr
                (Cons
                  (string->bytes
                    (string-append (head "HTTP/1.1" "100-continue" "3") "abc"))
                  (Nil))
                p)
              (want "HTTP/1.1" "100-continue" 1))
            (Cons
              (eq
                (feed-req pr
                  (pieces
                    (string-append (head "HTTP/1.1" "100-continue" "3") "abc"))
                  p)
                (want "HTTP/1.1" "100-continue" 1))
              (Cons
                (match (feed-until pr
                         (pieces (head "HTTP/1.0" "100-continue" "3"))
                         p)
                  ((ReqNeedMore _) true)
                  (_ false))
                (Cons
                  (match (feed-until pr
                           (pieces (head "HTTP/1.1" "100-continued" "3"))
                           p)
                    ((ReqNeedMore _) true)
                    (_ false))
                  (Cons
                    (eq
                      (feed-until pr
                        (pieces (head "HTTP/1.1" "100-continue" "10"))
                        p)
                      (ReqBad 413 "body too large"))
                    (Cons
                      (eq
                        (feed-until pr
                          (pieces
                            "GET / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\n\r\n")
                          p)
                        (ReqDone
                          (srv "GET"
                            "/"
                            ""
                            (Cons (Pair "Host" "h")
                              (Cons (Pair "Expect" "100-continue") (Nil)))
                            #x""
                            1)
                          #x""))
                      (Cons
                        (match (feed-until pr
                                 (pieces
                                   "POST / HTTP/1.1\r\nHost: h\r\nExpect: 100-continue\r\nTransfer-Encoding: chunked\r\n\r\n")
                                 p)
                          ((ReqContinue q)
                            (eq (feed-req pr (pieces "1\r\nx\r\n0\r\n\r\n") q)
                              (ReqDone
                                (srv "POST"
                                  "/"
                                  ""
                                  (Cons (Pair "Host" "h")
                                    (Cons (Pair "Expect" "100-continue")
                                      chunked))
                                  #x"78"
                                  1)
                                #x"")))
                          (_ false))
                        (Nil)))))))))))))
