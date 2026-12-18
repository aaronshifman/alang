(namespace http.internal)
(spec request-line : (-> Bytes
                       (! [exn] (Result (Pair String (Pair String Int)) Int)))
  (prop examples
    (fn ()
      (all
        (fn (x) (match x ((Pair s r) (eq (request-line (string->bytes s)) r))))
        (Cons (Pair "GET / HTTP/1.1" (Ok (Pair "GET" (Pair "/" 1))))
          (Cons (Pair "GET / HTTP/1.0" (Ok (Pair "GET" (Pair "/" 0))))
            (Cons (Pair "GET / HTTP/1.9" (Ok (Pair "GET" (Pair "/" 1))))
              (Cons
                (Pair "OPTIONS * HTTP/1.1" (Ok (Pair "OPTIONS" (Pair "*" 1))))
                (Cons
                  (Pair "M-SEARCH /a?b=c HTTP/1.1"
                    (Ok (Pair "M-SEARCH" (Pair "/a?b=c" 1))))
                  (Cons
                    (Pair "GET http://x:8/a?b HTTP/1.1"
                      (Ok (Pair "GET" (Pair "http://x:8/a?b" 1))))
                    (Cons
                      (Pair "GET /é HTTP/1.1" (Ok (Pair "GET" (Pair "/é" 1))))
                      (Cons (Pair "G@T / HTTP/1.1" (Err 400))
                        (Cons (Pair "GET  / HTTP/1.1" (Err 400))
                          (Cons (Pair "GET  HTTP/1.1" (Err 400))
                            (Cons (Pair "GET / HTTP/2.0" (Err 505))
                              (Cons (Pair "GET / HTTP/0.9" (Err 505))
                                (Cons (Pair "GET / HTTP/1.1 " (Err 400))
                                  (Cons (Pair "GET / http/1.1" (Err 400))
                                    (Cons (Pair "GET /a b HTTP/1.1" (Err 400))
                                      (Cons (Pair "GET / HTTP/1.x" (Err 400))
                                        (Cons (Pair "GET / HTTP/x.1" (Err 400))
                                          (Cons
                                            (Pair "GET / HTTP/1,1" (Err 400))
                                            (Cons
                                              (Pair "GET / HTTP/11" (Err 400))
                                              (Cons
                                                (Pair "GET / HTTP/1.10"
                                                  (Err 400))
                                                (Cons
                                                  (Pair "GET / XTTP/1.1"
                                                    (Err 400))
                                                  (Cons
                                                    (Pair "GET / HTTP/2.x"
                                                      (Err 400))
                                                    (Cons (Pair "" (Err 400))
                                                      (Cons
                                                        (Pair "GET" (Err 400))
                                                        (Cons
                                                          (Pair "GET /"
                                                            (Err 400))
                                                          (Cons
                                                            (Pair " / HTTP/1.1"
                                                              (Err 400))
                                                            (Cons
                                                              (Pair
                                                                "GET\t/ HTTP/1.1"
                                                                (Err 400))
                                                              (Cons
                                                                (Pair
                                                                  "GET / HTTP/1.1\r"
                                                                  (Err 400))
                                                                (Cons
                                                                  (Pair
                                                                    (string-append
                                                                      "GET /"
                                                                      (string-append
                                                                        (char->string
                                                                          (int->char
                                                                            1))
                                                                        " HTTP/1.1"))
                                                                    (Err 400))
                                                                  (Cons
                                                                    (Pair
                                                                      (string-append
                                                                        "GET /"
                                                                        (string-append
                                                                          (char->string
                                                                            (int->char
                                                                              127))
                                                                          " HTTP/1.1"))
                                                                      (Err 400))
                                                                    (Cons
                                                                      (Pair
                                                                        "é / HTTP/1.1"
                                                                        (Err
                                                                          400))
                                                                      (Cons
                                                                        (Pair
                                                                          "GET / HTTP/1/1"
                                                                          (Err
                                                                            400))
                                                                        (Cons
                                                                          (Pair
                                                                            "GET / HTTP/:.1"
                                                                            (Err
                                                                              400))
                                                                          (Nil)))))))))))))))))))))))))))))))))))))
  (prop generated
    (fn (m ps v)
      (let ((meth (as-token m)) (path (as-path ps)) (d (below v 10)))
        (eq
          (request-line
            (string->bytes
              (string-append meth
                (string-append " "
                  (string-append path
                    (string-append " HTTP/1." (from-int d)))))))
          (Ok (Pair meth (Pair path (if (eq d 0) 0 1)))))))))
