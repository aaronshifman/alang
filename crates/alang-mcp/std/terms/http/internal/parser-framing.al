(namespace http.internal)
(def parser-framing
  (fn (pr split)
    (let ((big 4611686018427387903)
          (h200 "HTTP/1.1 200 OK\r\n")
          (pad (fn (k) (repeat k "a"))))
      (Cons
        (parses pr
          split
          "HEAD"
          9
          "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nrest"
          (HttpDone (ok200 (cl "5") #x"") #x"72657374"))
        (Cons
          (parses pr
            split
            "HEAD"
            9
            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
            (HttpDone (ok200 chunked #x"") #x""))
          (Cons
            (parses pr
              split
              "GET"
              9
              "HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n"
              (HttpBad "bad transfer-encoding"))
            (Cons
              (parses pr
                split
                "GET"
                9
                "HTTP/1.0 200 OK\r\nTransfer-Encoding: gzip\r\n\r\nab"
                (HttpBad "bad transfer-encoding"))
              (Cons
                (parses pr
                  split
                  "GET"
                  9
                  "HTTP/1.0 200 OK\r\nTransfer-Encoding:\r\nContent-Length: 1\r\n\r\nab"
                  (HttpDone
                    (HttpResponse 200
                      "OK"
                      (Cons (Pair "Transfer-Encoding" "") (cl "1"))
                      #x"61")
                    #x"62"))
                (Cons
                  (parses pr
                    split
                    "HEAD"
                    9
                    "HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
                    (HttpDone (HttpResponse 200 "OK" chunked #x"") #x""))
                  (Cons
                    (parses pr
                      split
                      "HEAD"
                      9
                      "HTTP/1.1 100 C\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nab"
                      (HttpDone (ok200 (cl "2") #x"") #x"6162"))
                    (Cons
                      (parses pr
                        split
                        "GET"
                        9
                        "HTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 204 N\r\n\r\n"
                        (HttpDone (HttpResponse 204 "N" (Nil) #x"") #x""))
                      (Cons
                        (parses pr
                          split
                          "GET"
                          9
                          "HTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 100 C\r\n\r\nHTTP/1.1 204 N\r\n\r\n"
                          (HttpBad "too many interim responses"))
                        (Cons
                          (parses pr
                            split
                            "GET"
                            9
                            "HTTP/1.1 204 No\r\nContent-Length: 5\r\n\r\nab"
                            (HttpDone (HttpResponse 204 "No" (cl "5") #x"")
                              #x"6162"))
                          (Cons
                            (parses pr
                              split
                              "GET"
                              9
                              "HTTP/1.1 304 No\r\nContent-Length: 5\r\n\r\nab"
                              (HttpDone (HttpResponse 304 "No" (cl "5") #x"")
                                #x"6162"))
                            (Cons
                              (parses pr
                                split
                                "GET"
                                9
                                "HTTP/1.1 205 R\r\nContent-Length: 1\r\n\r\nab"
                                (HttpDone (HttpResponse 205 "R" (cl "1") #x"61")
                                  #x"62"))
                              (Cons
                                (parses pr
                                  split
                                  "GET"
                                  9
                                  "HTTP/1.1 303 R\r\nContent-Length: 1\r\n\r\nab"
                                  (HttpDone
                                    (HttpResponse 303 "R" (cl "1") #x"61")
                                    #x"62"))
                                (Cons
                                  (parses pr
                                    split
                                    "GET"
                                    9
                                    "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nx"
                                    (HttpDone (ok200 (cl "1") #x"78") #x""))
                                  (Cons
                                    (parses pr
                                      split
                                      "GET"
                                      9
                                      "HTTP/1.1 102 A\r\nX: 1\r\n\r\nHTTP/1.1 199 B\r\n\r\nHTTP/1.1 201 C\r\n\r\n"
                                      (HttpDone
                                        (HttpResponse 201 "C" (Nil) #x"")
                                        #x""))
                                    (Cons
                                      (parses pr
                                        split
                                        "GET"
                                        9
                                        "HTTP/1.1 101 Switching\r\nUpgrade: ws\r\n\r\nrest"
                                        (HttpDone
                                          (HttpResponse 101
                                            "Switching"
                                            (Cons (Pair "Upgrade" "ws") (Nil))
                                            #x"")
                                          #x"72657374"))
                                      (Cons
                                        (parses pr
                                          split
                                          "GET"
                                          9
                                          "HTTP/1.1 099 Low\r\n\r\nab"
                                          (HttpDone
                                            (HttpResponse 99
                                              "Low"
                                              (Nil)
                                              #x"6162")
                                            #x""))
                                        (Cons
                                          (parses pr
                                            split
                                            "GET"
                                            9
                                            "HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nab"
                                            (HttpDone (ok200 (cl "1") #x"61")
                                              #x"62"))
                                          (Cons
                                            (parses pr
                                              split
                                              "GET"
                                              9
                                              "HTTP/1.1 100 Continue\r\n\r\n"
                                              (HttpBad
                                                "connection closed early"))
                                            (Cons
                                              (parses pr
                                                split
                                                "GET"
                                                9
                                                "HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\n0123456789"
                                                (HttpTooLarge))
                                              (Cons
                                                (parses pr
                                                  split
                                                  "GET"
                                                  9
                                                  "HTTP/1.1 100 Continue\r\n\r\n\n"
                                                  (HttpBad "bad status line"))
                                                (Cons
                                                  (parses pr
                                                    split
                                                    "GET"
                                                    9
                                                    "HTTP/1.1 100 Continue\r\nX\r\n\r\n"
                                                    (HttpBad "bad header"))
                                                  (Cons
                                                    (parses pr
                                                      split
                                                      "GET"
                                                      9
                                                      "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n0\r\n\r\nzz"
                                                      (HttpDone
                                                        (ok200 chunked
                                                          #x"68656c6c6f")
                                                        #x"7a7a"))
                                                    (Cons
                                                      (parses pr
                                                        split
                                                        "GET"
                                                        9
                                                        "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n1\r\na\r\n0\r\n\r\n"
                                                        (HttpDone
                                                          (ok200
                                                            (Cons
                                                              (Pair
                                                                "Transfer-Encoding"
                                                                "gzip, chunked")
                                                              (Nil))
                                                            #x"61")
                                                          #x""))
                                                      (Cons
                                                        (parses pr
                                                          split
                                                          "GET"
                                                          99
                                                          "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked, gzip\r\n\r\n1\r\na\r\n0\r\n\r\n"
                                                          (HttpDone
                                                            (ok200
                                                              (Cons
                                                                (Pair
                                                                  "Transfer-Encoding"
                                                                  "chunked, gzip")
                                                                (Nil))
                                                              (string->bytes
                                                                "1\r\na\r\n0\r\n\r\n"))
                                                            #x""))
                                                        (Cons
                                                          (parses pr
                                                            split
                                                            "GET"
                                                            99
                                                            "HTTP/1.1 200 OK\r\nTransfer-Encoding: CHUNKED ,\r\n\r\n1\r\na\r\n0\r\n\r\n"
                                                            (HttpDone
                                                              (ok200
                                                                (Cons
                                                                  (Pair
                                                                    "Transfer-Encoding"
                                                                    "CHUNKED ,")
                                                                  (Nil))
                                                                #x"61")
                                                              #x""))
                                                          (Cons
                                                            (parses pr
                                                              split
                                                              "GET"
                                                              99
                                                              "HTTP/1.1 200 OK\r\nTransfer-Encoding:\r\nContent-Length: 1\r\n\r\nab"
                                                              (HttpDone
                                                                (ok200
                                                                  (Cons
                                                                    (Pair
                                                                      "Transfer-Encoding"
                                                                      "")
                                                                    (cl "1"))
                                                                  #x"61")
                                                                #x"62"))
                                                            (Cons
                                                              (parses pr
                                                                split
                                                                "GET"
                                                                99
                                                                "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nab\r\n0\r\n\r\n"
                                                                (HttpDone
                                                                  (ok200
                                                                    (append
                                                                      (cl "1")
                                                                      chunked)
                                                                    #x"6162")
                                                                  #x""))
                                                              (Cons
                                                                (parses pr
                                                                  split
                                                                  "GET"
                                                                  99
                                                                  "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\nTRANSFER-ENCODING: chunked\r\n\r\n0\r\n\r\n"
                                                                  (HttpDone
                                                                    (ok200
                                                                      (Cons
                                                                        (Pair
                                                                          "Transfer-Encoding"
                                                                          "gzip")
                                                                        (Cons
                                                                          (Pair
                                                                            "TRANSFER-ENCODING"
                                                                            "chunked")
                                                                          (Nil)))
                                                                      #x"")
                                                                    #x""))
                                                                (Cons
                                                                  (parses pr
                                                                    split
                                                                    "GET"
                                                                    99
                                                                    "HTTP/1.1 200 OK\r\nContent-Length: 05\r\n\r\nabcde"
                                                                    (HttpDone
                                                                      (ok200
                                                                        (cl
                                                                          "05")
                                                                        #x"6162636465")
                                                                      #x""))
                                                                  (Cons
                                                                    (parses pr
                                                                      split
                                                                      "GET"
                                                                      99
                                                                      "HTTP/1.1 200 OK\r\nContent-Length: 2, 2\r\ncontent-length: 02\r\n\r\nab"
                                                                      (HttpDone
                                                                        (ok200
                                                                          (Cons
                                                                            (Pair
                                                                              "Content-Length"
                                                                              "2, 2")
                                                                            (Cons
                                                                              (Pair
                                                                                "content-length"
                                                                                "02")
                                                                              (Nil)))
                                                                          #x"6162")
                                                                        #x""))
                                                                    (Cons
                                                                      (all
                                                                        (fn (v)
                                                                          (parses
                                                                            pr
                                                                            split
                                                                            "GET"
                                                                            99
                                                                            (string-append
                                                                              "HTTP/1.1 200 OK\r\nContent-Length: "
                                                                              (string-append
                                                                                v
                                                                                "\r\n\r\nab"))
                                                                            (HttpBad
                                                                              "bad content-length")))
                                                                        (Cons
                                                                          "2, 3"
                                                                          (Cons
                                                                            "-1"
                                                                            (Cons
                                                                              "+2"
                                                                              (Cons
                                                                                ""
                                                                                (Cons
                                                                                  "2a"
                                                                                  (Cons
                                                                                    "0x2"
                                                                                    (Cons
                                                                                      "2,"
                                                                                      (Cons
                                                                                        "1 1"
                                                                                        (Nil))))))))))
                                                                      (Cons
                                                                        (parses
                                                                          pr
                                                                          split
                                                                          "GET"
                                                                          99
                                                                          "HTTP/1.1 200 OK\r\nContent-Length: 1\r\nContent-Length: 2\r\n\r\nab"
                                                                          (HttpBad
                                                                            "bad content-length"))
                                                                        (Cons
                                                                          (parses
                                                                            pr
                                                                            split
                                                                            "GET"
                                                                            99
                                                                            "HTTP/1.1 200 OK\r\nContent-Length: x\r\nContent-Length: 2\r\n\r\nab"
                                                                            (HttpBad
                                                                              "bad content-length"))
                                                                          (Cons
                                                                            (parses
                                                                              pr
                                                                              split
                                                                              "GET"
                                                                              99
                                                                              "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: x\r\n\r\nab"
                                                                              (HttpBad
                                                                                "bad content-length"))
                                                                            (Cons
                                                                              (parses
                                                                                pr
                                                                                split
                                                                                "GET"
                                                                                99
                                                                                "HTTP/1.1 200 OK\r\nContent-Length: 99999999999999999999\r\n\r\nab"
                                                                                (HttpTooLarge))
                                                                              (Cons
                                                                                (parses
                                                                                  pr
                                                                                  split
                                                                                  "GET"
                                                                                  99
                                                                                  "HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nab"
                                                                                  (HttpTooLarge))
                                                                                (Cons
                                                                                  (parses
                                                                                    pr
                                                                                    split
                                                                                    "GET"
                                                                                    2
                                                                                    "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc"
                                                                                    (HttpTooLarge))
                                                                                  (Cons
                                                                                    (parses
                                                                                      pr
                                                                                      split
                                                                                      "GET"
                                                                                      3
                                                                                      "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc"
                                                                                      (HttpDone
                                                                                        (ok200
                                                                                          (cl
                                                                                            "3")
                                                                                          #x"616263")
                                                                                        #x""))
                                                                                    (Cons
                                                                                      (parses
                                                                                        pr
                                                                                        split
                                                                                        "GET"
                                                                                        big
                                                                                        "HTTP/1.1 200 OK\r\nContent-Length: 4611686018427387904\r\n\r\n"
                                                                                        (HttpTooLarge))
                                                                                      (Cons
                                                                                        (parses
                                                                                          pr
                                                                                          split
                                                                                          "GET"
                                                                                          big
                                                                                          "HTTP/1.1 200 OK\r\nContent-Length: 4611686018427387903\r\n\r\n"
                                                                                          (HttpBad
                                                                                            "connection closed early"))
                                                                                        (Cons
                                                                                          (parses
                                                                                            pr
                                                                                            split
                                                                                            "GET"
                                                                                            99
                                                                                            "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nabc"
                                                                                            (HttpBad
                                                                                              "connection closed early"))
                                                                                          (Cons
                                                                                            (parses
                                                                                              pr
                                                                                              split
                                                                                              "GET"
                                                                                              99
                                                                                              "HTTP/1.1 200 OK\r\nContent-Length: 5"
                                                                                              (HttpBad
                                                                                                "connection closed early"))
                                                                                            (Cons
                                                                                              (parses
                                                                                                pr
                                                                                                split
                                                                                                "GET"
                                                                                                99
                                                                                                ""
                                                                                                (HttpBad
                                                                                                  "connection closed early"))
                                                                                              (Cons
                                                                                                (parses
                                                                                                  pr
                                                                                                  split
                                                                                                  "GET"
                                                                                                  3
                                                                                                  "HTTP/1.1 200 OK\r\n\r\nabc"
                                                                                                  (HttpDone
                                                                                                    (ok200
                                                                                                      (Nil)
                                                                                                      #x"616263")
                                                                                                    #x""))
                                                                                                (Cons
                                                                                                  (parses
                                                                                                    pr
                                                                                                    split
                                                                                                    "GET"
                                                                                                    2
                                                                                                    "HTTP/1.1 200 OK\r\n\r\nabc"
                                                                                                    (HttpTooLarge))
                                                                                                  (Cons
                                                                                                    (parses
                                                                                                      pr
                                                                                                      split
                                                                                                      "GET"
                                                                                                      0
                                                                                                      "HTTP/1.1 200 OK\r\n\r\n"
                                                                                                      (HttpDone
                                                                                                        (ok200
                                                                                                          (Nil)
                                                                                                          #x"")
                                                                                                        #x""))
                                                                                                    (Nil)))))))))))))))))))))))))))))))))))))))))))))))))))
