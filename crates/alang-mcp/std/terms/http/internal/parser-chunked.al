(namespace http.internal)
(def parser-chunked
  (fn (pr split)
    (let ((big 4611686018427387903)
          (h200 "HTTP/1.1 200 OK\r\n")
          (pad (fn (k) (repeat k "a"))))
      (Cons
        (all
          (fn (c)
            (match c
              ((Pair s b)
                (parses pr
                  split
                  "GET"
                  99
                  (string-append
                    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
                    s)
                  (HttpDone (ok200 chunked b) #x"")))))
          (Cons (Pair "a\r\n0123456789\r\n0\r\n\r\n" #x"30313233343536373839")
            (Cons (Pair "A\r\n0123456789\r\n0\r\n\r\n" #x"30313233343536373839")
              (Cons
                (Pair "0a\r\n0123456789\r\n0\r\n\r\n" #x"30313233343536373839")
                (Cons (Pair "1;name=val\r\nx\r\n0;e\r\n\r\n" #x"78")
                  (Cons (Pair "1 ; x\r\nx\r\n0\r\n\r\n" #x"78")
                    (Cons (Pair " 1\t\r\nx\r\n000\r\n\r\n" #x"78")
                      (Cons (Pair "1\nx\n0\n\n" #x"78")
                        (Cons
                          (Pair "1\r\nx\r\n0\r\nX: 1\r\n 2\r\n\t3\r\n\r\n"
                            #x"78")
                          (Cons
                            (Pair
                              "2\r\nab\r\n1\r\nc\r\n0\r\nX-T: 1\r\nY: 2\r\n\r\n"
                              #x"616263")
                            (Cons (Pair "0\r\n\r\n" #x"") (Nil))))))))))))
        (Cons
          (all
            (fn (c)
              (match c
                ((Pair s r)
                  (parses pr
                    split
                    "GET"
                    5
                    (string-append
                      "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
                      s)
                    r))))
            (Cons (Pair "g\r\n" (HttpBad "bad chunk size"))
              (Cons (Pair "\r\n" (HttpBad "bad chunk size"))
                (Cons (Pair "-5\r\n" (HttpBad "bad chunk size"))
                  (Cons (Pair ";x\r\n" (HttpBad "bad chunk size"))
                    (Cons (Pair "\nx" (HttpBad "bad chunk size"))
                      (Cons (Pair "1\r\na\r\n\nx" (HttpBad "bad chunk size"))
                        (Cons (Pair "1\na\n\nx" (HttpBad "bad chunk size"))
                          (Cons (Pair "1\r\naX" (HttpBad "bad chunk"))
                            (Cons (Pair "1\r\na\rX" (HttpBad "bad chunk"))
                              (Cons
                                (Pair "1\r\na\r"
                                  (HttpBad "connection closed early"))
                                (Cons
                                  (Pair "1\r\na"
                                    (HttpBad "connection closed early"))
                                  (Cons
                                    (Pair "1\r\n"
                                      (HttpBad "connection closed early"))
                                    (Cons
                                      (Pair "1"
                                        (HttpBad "connection closed early"))
                                      (Cons
                                        (Pair "0\r\nX: 1\r\n"
                                          (HttpBad "connection closed early"))
                                        (Cons
                                          (Pair "0\r\n 2\r\n\r\n"
                                            (HttpBad "bad header"))
                                          (Cons
                                            (Pair "1\r\nx\r\n0\r\n 2\r\n\r\n"
                                              (HttpBad "bad header"))
                                            (Cons
                                              (Pair
                                                "0\r\nX: 1\r\nnocolon\r\n\r\n"
                                                (HttpBad "bad header"))
                                              (Cons
                                                (Pair
                                                  "0\r\nX: 1\r\n\t2\r\n\rx\r\n"
                                                  (HttpBad "bad header"))
                                                (Cons
                                                  (Pair
                                                    "0\r\nX: 1\r\nY: a\rb\r\n\r\n"
                                                    (HttpBad "bad header"))
                                                  (Cons
                                                    (Pair "0\r\nnocolon\r\n\r\n"
                                                      (HttpBad "bad header"))
                                                    (Cons
                                                      (Pair "6\r\n"
                                                        (HttpTooLarge))
                                                      (Cons
                                                        (Pair
                                                          "3\r\nabc\r\n3\r\n"
                                                          (HttpTooLarge))
                                                        (Cons
                                                          (Pair
                                                            "3\r\nabc\r\n2\r\nde\r\n0\r\n\r\nz"
                                                            (HttpDone
                                                              (ok200 chunked
                                                                #x"6162636465")
                                                              #x"7a"))
                                                          (Cons
                                                            (Pair
                                                              "ffffffffffffffffffffffff\r\n"
                                                              (HttpTooLarge))
                                                            (Cons
                                                              (Pair
                                                                "fffffffffffffffffffffffg\r\n"
                                                                (HttpBad
                                                                  "bad chunk size"))
                                                              (Nil)))))))))))))))))))))))))))
          (Cons
            (parses pr
              split
              "GET"
              big
              "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n4000000000000000\r\n"
              (HttpTooLarge))
            (Cons
              (parses pr
                split
                "GET"
                big
                "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3fffffffffffffff\r\n"
                (HttpBad "connection closed early"))
              (Nil))))))))
