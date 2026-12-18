(namespace http.internal)
(spec bad-response : (forall (e)
                       (-> (ServerResponse e) (! [exn] (Option String))))
  (prop examples
    (fn ()
      (all (fn (x) (match x ((Pair r want) (eq (bad-response r) want))))
        (Cons (Pair (text 200 "x") (None))
          (Cons (Pair (status 100) (Some "status 100"))
            (Cons (Pair (status 599) (None))
              (Cons (Pair (status 199) (Some "status 199"))
                (Cons (Pair (status 99) (Some "status 99"))
                  (Cons (Pair (status 600) (Some "status 600"))
                    (Cons (Pair (status -1) (Some "status -1"))
                      (Cons
                        (Pair
                          (SrvResponse 200
                            (Cons (Pair "X" "a\tb") (Nil))
                            (BodyFull #x""))
                          (None))
                        (Cons
                          (Pair
                            (SrvResponse 200
                              (Cons (Pair "X" "a\r\nY: 1") (Nil))
                              (BodyFull #x""))
                            (Some "header X"))
                          (Cons
                            (Pair
                              (SrvResponse 200
                                (Cons (Pair "A" "1")
                                  (Cons (Pair "a b" "1") (Nil)))
                                (BodyFull #x""))
                              (Some "header a b"))
                            (Cons
                              (Pair
                                (SrvResponse 200
                                  (Cons (Pair "" "1") (Nil))
                                  (BodyFull #x""))
                                (Some "header "))
                              (Cons
                                (Pair (bytes 200 "text/x\n" #x"")
                                  (Some "header Content-Type"))
                                (Cons
                                  (Pair
                                    (SrvResponse 200
                                      (Cons (Pair "Content-Length" "\r")
                                        (Cons (Pair "connection" "\n") (Nil)))
                                      (BodyFull #x""))
                                    (None))
                                  (Nil))))))))))))))))))
