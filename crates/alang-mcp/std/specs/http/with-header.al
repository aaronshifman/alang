(namespace http)
(spec with-header : (forall (e)
                      (-> String
                        String
                        (ServerResponse e)
                        (! [exn] (ServerResponse e))))
  (prop examples
    (fn ()
      (let ((r
              (SrvResponse 200
                (Cons (Pair "A" "1")
                  (Cons (Pair "x" "1")
                    (Cons (Pair "B" "2") (Cons (Pair "X" "3") (Nil)))))
                (BodyFull #x"61")))
            (bad
              (fn (k v)
                (panicked?
                  (catch-fault (fn () (resp-status (with-header k v r))))))))
        (all (fn (x) x)
          (Cons
            (resp-is (with-header "X" "2" r)
              200
              (Cons (Pair "A" "1")
                (Cons (Pair "B" "2") (Cons (Pair "X" "2") (Nil))))
              #x"61")
            (Cons
              (resp-is (with-header "Y" "a\tb" r)
                200
                (append (resp-headers r) (Cons (Pair "Y" "a\tb") (Nil)))
                #x"61")
              (Cons
                (resp-is (with-header "x-y" "" (status 204))
                  204
                  (Cons (Pair "x-y" "") (Nil))
                  #x"")
                (Cons
                  (eq
                    (catch-fault
                      (fn () (resp-status (with-header "a b" "1" r))))
                    (Err
                      (Pair "eval.panic"
                        "with-header: the header name is not a token")))
                  (Cons
                    (eq
                      (catch-fault
                        (fn () (resp-status (with-header "X-Y" "\r" r))))
                      (Err
                        (Pair "eval.panic"
                          "with-header: a control byte in the value of X-Y")))
                    (Cons (bad "a b" "1")
                      (Cons (bad "" "1")
                        (Cons (bad "a:b" "1")
                          (Cons (bad "é" "1")
                            (Cons (bad "X" "x\r\ny")
                              (Cons (bad "X" "\n")
                                (Cons (bad "X" (char->string (int->char 0)))
                                  (Cons (bad "X" (char->string (int->char 127)))
                                    (Cons
                                      (bad "X" (char->string (int->char 31)))
                                      (Nil)))))))))))))))))))
  (prop replaces
    (fn (k v hs1 hs2)
      (let ((name (as-token k))
            (val (as-value v))
            (a (sample-headers hs1))
            (z (sample-headers hs2)))
        (let ((others
                (fn (hs)
                  (filter
                    (fn (p)
                      (match p ((Pair n _) (not (eq (lower n) (lower name))))))
                    hs))))
          (eq
            (resp-headers
              (with-header name
                val
                (SrvResponse 200
                  (append a (Cons (Pair (lower name) "old") z))
                  (BodyFull #x""))))
            (append (others (append a z)) (Cons (Pair name val) (Nil))))))))
  (prop sets
    (fn (k v hs c b)
      (let ((name (as-token k)) (val (as-value v)) (hs0 (sample-headers hs)))
        (let ((r (with-header name val (SrvResponse c hs0 (BodyFull b)))))
          (if (eq (header-get (upper name) (resp-headers r)) (Some val))
            (if (eq (resp-status r) c) (eq (body-bytes r) b) false)
            false))))))
