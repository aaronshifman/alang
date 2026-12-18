(namespace http.internal)
(def parser-status
  (fn (pr split)
    (let ((big 4611686018427387903)
          (h200 "HTTP/1.1 200 OK\r\n")
          (pad (fn (k) (repeat k "a"))))
      (Cons
        (parses pr
          split
          "GET"
          9
          "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n"
          (HttpDone (ok200 (cl "0") #x"") #x""))
        (Cons
          (parses pr
            split
            "GET"
            9
            "HTTP/1.0 404 Not Found\r\n\r\n"
            (HttpDone (HttpResponse 404 "Not Found" (Nil) #x"") #x""))
          (Cons
            (parses pr
              split
              "GET"
              9
              "HTTP/1.1 200 OK\r\nX: a\rb\r\n\r\n"
              (HttpBad "bad header"))
            (Cons
              (parses pr
                split
                "GET"
                9
                (string-append "HTTP/1.1 200 OK\r\nX: a"
                  (string-append (char->string (int->char 0)) "b\r\n\r\n"))
                (HttpBad "bad header"))
              (Cons
                (parses pr
                  split
                  "GET"
                  9
                  "HTTP/1.1 200 OK\r\nX: a\r\n  b \r\n\tc\r\nY: 1\r\nContent-Length: 0\r\n\r\n"
                  (HttpDone
                    (ok200
                      (Cons (Pair "X" "a b c") (Cons (Pair "Y" "1") (cl "0")))
                      #x"")
                    #x""))
                (Cons
                  (parses pr
                    split
                    "GET"
                    9
                    "HTTP/1.1 200 OK\r\nX:\r\n \r\n b\r\nContent-Length: 0\r\n\r\n"
                    (HttpDone (ok200 (Cons (Pair "X" "b") (cl "0")) #x"") #x""))
                  (Cons
                    (parses pr
                      split
                      "GET"
                      9
                      "HTTP/1.1 200 OK\r\n b\r\n\r\n"
                      (HttpBad "bad header"))
                    (Cons
                      (parses pr
                        split
                        "GET"
                        9
                        "HTTP/1.1 200 OK\r\nX: a\r\n b\rc\r\n\r\n"
                        (HttpBad "bad header"))
                      (Cons
                        (parses pr
                          split
                          "GET"
                          9
                          "HTTP/1.1 200\r\n\r\nab"
                          (HttpDone (HttpResponse 200 "" (Nil) #x"6162") #x""))
                        (Cons
                          (parses pr
                            split
                            "GET"
                            9
                            "HTTP/1.1 abc\r\n\r\n"
                            (HttpBad "bad status line"))
                          (Cons
                            (parses pr
                              split
                              "GET"
                              9
                              "\r\n"
                              (HttpBad "bad status line"))
                            (Cons
                              (parses pr
                                split
                                "GET"
                                9
                                "\n\n"
                                (HttpBad "bad status line"))
                              (Cons
                                (parses pr
                                  split
                                  "GET"
                                  9
                                  "HTTP/1.1 200 OK\nContent-Length: 2\n\nhi"
                                  (HttpDone (ok200 (cl "2") #x"6869") #x""))
                                (Cons
                                  (parses pr
                                    split
                                    "GET"
                                    9
                                    "HTTP/1.1 200 OK\r\r\nContent-Length: 0\r\n\r\n"
                                    (HttpDone
                                      (HttpResponse 200 "OK\r" (cl "0") #x"")
                                      #x""))
                                  (Cons
                                    (parses pr
                                      split
                                      "GET"
                                      9
                                      "HTTP/1.1 200 OK\r\nX: 1\r\nY\r\n\r\n"
                                      (HttpBad "bad header"))
                                    (Cons
                                      (parses pr
                                        split
                                        "GET"
                                        9
                                        "HTTP/1.1 200 OK\r\n: 1\r\n\r\n"
                                        (HttpBad "bad header"))
                                      (Cons
                                        (parses pr
                                          split
                                          "GET"
                                          9
                                          "HTTP/1.1 200 OK\r\nX:  a b \t\r\nContent-Length:0\r\n\r\n"
                                          (HttpDone
                                            (ok200
                                              (Cons (Pair "X" "a b") (cl "0"))
                                              #x"")
                                            #x""))
                                        (Nil)))))))))))))))))))))
