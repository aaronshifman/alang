(namespace http.internal)
(def parser-limits
  (fn (pr split)
    (let ((big 4611686018427387903)
          (h200 "HTTP/1.1 200 OK\r\n")
          (pad (fn (k) (repeat k "a"))))
      (Cons
        (limited pr
          split
          64
          (string-append h200
            (string-append "X: " (string-append (pad 40) "\r\n\r\n")))
          (HttpDone (ok200 (Cons (Pair "X" (pad 40)) (Nil)) #x"") #x""))
        (Cons
          (limited pr
            split
            64
            (string-append h200
              (string-append "X: " (string-append (pad 41) "\r\n\r\n")))
            (HttpBad "head too large"))
          (Cons
            (limited pr
              split
              64
              (string-append h200 (string-append "X: " (pad 43)))
              (HttpBad "connection closed early"))
            (Cons
              (limited pr
                split
                64
                (string-append h200 (string-append "X: " (pad 44)))
                (HttpBad "head too large"))
              (Cons
                (limited pr
                  split
                  64
                  (string-append h200
                    (string-append "X: " (string-append (pad 42) "\n\n")))
                  (HttpDone (ok200 (Cons (Pair "X" (pad 42)) (Nil)) #x"") #x""))
                (Cons
                  (limited pr
                    split
                    64
                    (string-append h200
                      (string-append "X: " (string-append (pad 43) "\n\n")))
                    (HttpBad "head too large"))
                  (Cons
                    (limited pr
                      split
                      64
                      (string-append h200
                        (string-append "X: 1\r\nX: "
                          (string-append (pad 34) "\r\n\r\n")))
                      (HttpDone
                        (ok200
                          (Cons (Pair "X" "1") (Cons (Pair "X" (pad 34)) (Nil)))
                          #x"")
                        #x""))
                    (Cons
                      (limited pr
                        split
                        64
                        (string-append h200
                          (string-append "X: 1\r\nX: "
                            (string-append (pad 35) "\r\n\r\n")))
                        (HttpBad "head too large"))
                      (Cons
                        (limited pr
                          split
                          64
                          (string-append "HTTP/1.1 100 Continue\r\nX: "
                            (string-append (pad 34)
                              (string-append "\r\n\r\n"
                                (string-append h200
                                  (string-append "X: "
                                    (string-append (pad 40) "\r\n\r\n"))))))
                          (HttpDone
                            (ok200 (Cons (Pair "X" (pad 40)) (Nil)) #x"")
                            #x""))
                        (Cons
                          (limited pr
                            split
                            64
                            (string-append "HTTP/1.1 100 Continue\r\nX: "
                              (string-append (pad 35) "\r\n\r\n"))
                            (HttpBad "head too large"))
                          (Cons
                            (limited pr
                              split
                              64
                              (string-append "HTTP/1.1 100 Continue\r\n\r\n"
                                (string-append h200
                                  (string-append "X: "
                                    (string-append (pad 41) "\r\n\r\n"))))
                              (HttpBad "head too large"))
                            (Cons
                              (limited pr
                                split
                                64
                                (string-append h200
                                  (string-append
                                    "Transfer-Encoding: chunked\r\n\r\n0\r\nX: "
                                    (string-append (pad 57) "\r\n\r\n")))
                                (HttpDone (ok200 chunked #x"") #x""))
                              (Cons
                                (limited pr
                                  split
                                  64
                                  (string-append h200
                                    (string-append
                                      "Transfer-Encoding: chunked\r\n\r\n0\r\nX: "
                                      (string-append (pad 58) "\r\n\r\n")))
                                  (HttpBad "trailers too large"))
                                (Cons
                                  (limited pr
                                    split
                                    64
                                    (string-append h200
                                      (string-append
                                        "Transfer-Encoding: chunked\r\n\r\n0\r\nX: "
                                        (pad 60)))
                                    (HttpBad "connection closed early"))
                                  (Cons
                                    (limited pr
                                      split
                                      64
                                      (string-append h200
                                        (string-append
                                          "Transfer-Encoding: chunked\r\n\r\n0\r\nX: "
                                          (pad 61)))
                                      (HttpBad "trailers too large"))
                                    (Cons
                                      (limited pr
                                        split
                                        64
                                        (string-append h200
                                          (string-append
                                            "Transfer-Encoding: chunked\r\n\r\n0\r\nX: 1\r\nX: "
                                            (string-append (pad 51)
                                              "\r\n\r\n")))
                                        (HttpDone (ok200 chunked #x"") #x""))
                                      (Cons
                                        (limited pr
                                          split
                                          64
                                          (string-append h200
                                            (string-append
                                              "Transfer-Encoding: chunked\r\n\r\n0\r\nX: 1\r\nX: "
                                              (string-append (pad 52)
                                                "\r\n\r\n")))
                                          (HttpBad "trailers too large"))
                                        (Cons
                                          (limited pr
                                            split
                                            64
                                            (string-append h200
                                              (string-append
                                                "Transfer-Encoding: chunked\r\n\r\n"
                                                (string-append (repeat 62 "0")
                                                  "\r\n\r\nz")))
                                            (HttpDone (ok200 chunked #x"")
                                              #x"7a"))
                                          (Cons
                                            (limited pr
                                              split
                                              64
                                              (string-append h200
                                                (string-append
                                                  "Transfer-Encoding: chunked\r\n\r\n"
                                                  (string-append (repeat 62 "1")
                                                    "\r\n")))
                                              (HttpTooLarge))
                                            (Cons
                                              (limited pr
                                                split
                                                64
                                                (string-append h200
                                                  (string-append
                                                    "Transfer-Encoding: chunked\r\n\r\n"
                                                    (string-append
                                                      (repeat 63 "0")
                                                      "\r\n\r\n")))
                                                (HttpBad "bad chunk size"))
                                              (Cons
                                                (limited pr
                                                  split
                                                  64
                                                  (string-append h200
                                                    (string-append
                                                      "Transfer-Encoding: chunked\r\n\r\n"
                                                      (repeat 63 "0")))
                                                  (HttpBad
                                                    "connection closed early"))
                                                (Cons
                                                  (limited pr
                                                    split
                                                    64
                                                    (string-append h200
                                                      (string-append
                                                        "Transfer-Encoding: chunked\r\n\r\n"
                                                        (repeat 64 "0")))
                                                    (HttpBad "bad chunk size"))
                                                  (Cons
                                                    (limited pr
                                                      split
                                                      64
                                                      (string-append h200
                                                        (string-append
                                                          "Transfer-Encoding: chunked\r\n\r\n1\r\na\r\n"
                                                          (string-append
                                                            (repeat 62 "0")
                                                            "\r\n\r\n")))
                                                      (HttpDone
                                                        (ok200 chunked #x"61")
                                                        #x""))
                                                    (Nil)))))))))))))))))))))))))))
