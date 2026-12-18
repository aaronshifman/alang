(namespace http.internal)
(def parser-waits
  (fn (pr split)
    (let ((big 4611686018427387903)
          (h200 "HTTP/1.1 200 OK\r\n")
          (pad (fn (k) (repeat k "a"))))
      (Cons
        (waits pr
          9
          "HTTP/1.0 200 OK\r\nContent-Length: 5\r\n\r\nhe"
          (HttpNeedMore
            (HttpParser false
              9
              65536
              #x""
              (Body (HttpResponse 200 "OK" (cl "5") #x"")
                (Sized 3)
                (Cons (Pair 0 #x"6865") (Nil))
                0))))
        (Cons
          (waits pr
            9
            "HTTP/1.1 200 OK\r\nX: 1"
            (HttpNeedMore
              (HttpParser false
                9
                65536
                #x"583a2031"
                (Head 4 17 (Cons (string->bytes "HTTP/1.1 200 OK") (Nil)) 0))))
          (Cons
            (waits pr
              9
              "HTTP/1.1 200 OK\r\nX: 1\r\n"
              (HttpNeedMore
                (HttpParser false
                  9
                  65536
                  #x""
                  (Head 0
                    23
                    (Cons #x"583a2031"
                      (Cons (string->bytes "HTTP/1.1 200 OK") (Nil)))
                    0))))
            (Cons
              (waits pr
                9
                "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhe"
                (HttpNeedMore
                  (HttpParser false
                    9
                    65536
                    #x""
                    (Body (ok200 (cl "5") #x"")
                      (Sized 3)
                      (Cons (Pair 0 #x"6865") (Nil))
                      0))))
              (Cons
                (waits pr
                  9
                  "HTTP/1.1 200 OK\r\n\r\nabc"
                  (HttpNeedMore
                    (HttpParser false
                      9
                      65536
                      #x""
                      (Body (ok200 (Nil) #x"")
                        (UntilClose)
                        (Cons (Pair 0 #x"616263") (Nil))
                        3))))
                (Cons
                  (waits pr
                    9
                    "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5"
                    (HttpNeedMore
                      (HttpParser false
                        9
                        65536
                        #x"35"
                        (Body (ok200 chunked #x"") (ChunkLine 1) (Nil) 0))))
                  (Cons
                    (waits pr
                      9
                      "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhe"
                      (HttpNeedMore
                        (HttpParser false
                          9
                          65536
                          #x""
                          (Body (ok200 chunked #x"")
                            (ChunkData 3)
                            (Cons (Pair 0 #x"6865") (Nil))
                            2))))
                    (Cons
                      (waits pr
                        9
                        "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhe"
                        (HttpNeedMore
                          (HttpParser false
                            9
                            65536
                            #x""
                            (Body (ok200 chunked #x"")
                              (ChunkEnd)
                              (Cons (Pair 0 #x"6865") (Nil))
                              2))))
                      (Cons
                        (waits pr
                          9
                          "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nhe\r"
                          (HttpNeedMore
                            (HttpParser false
                              9
                              65536
                              #x"0d"
                              (Body (ok200 chunked #x"")
                                (ChunkEnd)
                                (Cons (Pair 0 #x"6865") (Nil))
                                2))))
                        (Cons
                          (waits pr
                            9
                            "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n0\r\nX: 1\r\nY"
                            (HttpNeedMore
                              (HttpParser false
                                9
                                65536
                                #x"59"
                                (Body (ok200 chunked #x"")
                                  (Trailer 1 6)
                                  (Nil)
                                  0))))
                          (Cons
                            (waits pr
                              9
                              "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n0\r\nX: 1\r\nY"
                              (HttpNeedMore
                                (HttpParser false
                                  9
                                  65536
                                  #x"59"
                                  (Body (ok200 chunked #x"")
                                    (Trailer 1 6)
                                    (Cons (Pair 0 #x"61") (Nil))
                                    1))))
                            (Cons
                              (waits pr
                                9
                                "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n1\r\nb"
                                (HttpNeedMore
                                  (HttpParser false
                                    9
                                    65536
                                    #x""
                                    (Body (ok200 chunked #x"")
                                      (ChunkEnd)
                                      (Cons (Pair 1 #x"6162") (Nil))
                                      2))))
                              (Cons
                                (eq
                                  (feed-open pr
                                    (response-parser "GET" 9)
                                    (Cons
                                      (string->bytes
                                        "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\na")
                                      (Cons #x"62" (Nil))))
                                  (HttpNeedMore
                                    (HttpParser false
                                      9
                                      65536
                                      #x""
                                      (Body (ok200 (cl "3") #x"")
                                        (Sized 1)
                                        (Cons (Pair 1 #x"6162") (Nil))
                                        0))))
                                (Cons
                                  (eq
                                    (pr #x""
                                      (HttpParser false
                                        9
                                        65536
                                        #x""
                                        (Body (ok200 (Nil) #x"")
                                          (UntilClose)
                                          (Nil)
                                          0)))
                                    (HttpDone (ok200 (Nil) #x"") #x""))
                                  (Nil))))))))))))))))))
