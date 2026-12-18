(namespace http)
(spec make-request : (-> String
                       String
                       (List (Pair String String))
                       Bytes
                       (! [exn] ServerRequest))
  (prop examples
    (fn ()
      (let ((req
              (fn (path q hs)
                (SrvRequest "GET"
                  path
                  q
                  (query-pairs q)
                  hs
                  #x""
                  (Pair "127.0.0.1" 0)
                  1
                  (Nil))))
            (bad
              (fn (m t)
                (panicked?
                  (catch-fault
                    (fn () (req-method (make-request m t (Nil) #x""))))))))
        (all (fn (x) x)
          (Cons
            (eq (make-request "GET" "/a?x=1" (Nil) #x"") (req "/a" "x=1" (Nil)))
            (Cons
              (eq (req-query (make-request "GET" "/a?x=1" (Nil) #x""))
                (Cons (Pair "x" "1") (Nil)))
              (Cons
                (eq (make-request "POST" "/p" (cl "2") #x"6869")
                  (SrvRequest "POST"
                    "/p"
                    ""
                    (Nil)
                    (cl "2")
                    #x"6869"
                    (Pair "127.0.0.1" 0)
                    1
                    (Nil)))
                (Cons
                  (eq (req-query (make-request "GET" "/q?a+b=%41&c" (Nil) #x""))
                    (Cons (Pair "a b" "A") (Cons (Pair "c" "") (Nil))))
                  (Cons
                    (eq (make-request "OPTIONS" "*" (Nil) #x"")
                      (SrvRequest "OPTIONS"
                        "*"
                        ""
                        (Nil)
                        (Nil)
                        #x""
                        (Pair "127.0.0.1" 0)
                        1
                        (Nil)))
                    (Cons
                      (eq
                        (make-request "GET"
                          "http://x:8/a?b"
                          (Cons (Pair "X" "1") (Cons (Pair "host" "o") (Nil)))
                          #x"")
                        (req "/a"
                          "b"
                          (Cons (Pair "X" "1")
                            (Cons (Pair "host" "x:8") (Nil)))))
                      (Cons
                        (eq
                          (make-request "GET"
                            "https://x/"
                            (Cons (Pair "X" "1") (Nil))
                            #x"")
                          (req "/"
                            ""
                            (Cons (Pair "X" "1")
                              (Cons (Pair "Host" "x") (Nil)))))
                        (Cons
                          (eq
                            (make-request "GET"
                              "/a"
                              (Cons (Pair "Host" "o") (Nil))
                              #x"")
                            (req "/a" "" (Cons (Pair "Host" "o") (Nil))))
                          (Cons
                            (eq
                              (make-request "GET"
                                "http://x/"
                                (Cons (Pair "Host" "") (Nil))
                                #x"")
                              (req "/" "" (Cons (Pair "Host" "x") (Nil))))
                            (Cons
                              (eq
                                (catch-fault
                                  (fn ()
                                    (req-method
                                      (make-request "GET" "x" (Nil) #x""))))
                                (Err
                                  (Pair "eval.panic"
                                    "make-request: bad request target: x")))
                              (Cons (bad "GET" "")
                                (Cons (bad "GET" "x")
                                  (Cons (bad "GET" "*")
                                    (Cons (bad "GET" "/a#b")
                                      (Cons (bad "GET" "ftp://x/")
                                        (Cons (bad "CONNECT" "h:443")
                                          (Nil)))))))))))))))))))))
  (prop origin
    (fn (n ps q hs b)
      (let ((m (method-of n))
            (path (as-path ps))
            (qq (as-query q))
            (hs0 (sample-headers hs)))
        (eq (make-request m (target path qq) hs0 b)
          (SrvRequest m
            path
            qq
            (query-pairs qq)
            hs0
            b
            (Pair "127.0.0.1" 0)
            1
            (Nil)))))))
