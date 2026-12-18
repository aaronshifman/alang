(namespace http.internal)
(spec vary-add : (forall (e)
                   (-> String (ServerResponse e) (! [exn] (ServerResponse e))))
  (prop examples
    (fn ()
      (let ((vary
              (fn (hs)
                (resp-headers
                  (vary-add "Origin" (SrvResponse 200 hs (BodyFull #x"")))))))
        (all (fn (x) x)
          (Cons (eq (vary (Nil)) (Cons (Pair "Vary" "Origin") (Nil)))
            (Cons
              (eq
                (vary
                  (Cons (Pair "vary" "Accept-Encoding")
                    (Cons (Pair "A" "1") (Nil))))
                (Cons (Pair "A" "1")
                  (Cons (Pair "Vary" "Accept-Encoding, Origin") (Nil))))
              (Cons
                (eq
                  (vary
                    (Cons (Pair "Vary" "a") (Cons (Pair "VARY" " b ") (Nil))))
                  (Cons (Pair "Vary" "a, b, Origin") (Nil)))
                (Cons
                  (eq (vary (Cons (Pair "Vary" "Accept, origin") (Nil)))
                    (Cons (Pair "Vary" "Accept, origin") (Nil)))
                  (Cons
                    (eq (vary (Cons (Pair "Vary" "*") (Nil)))
                      (Cons (Pair "Vary" "*") (Nil)))
                    (Cons
                      (eq (vary (Cons (Pair "Vary" "") (Nil)))
                        (Cons (Pair "Vary" "Origin") (Nil)))
                      (Cons
                        (eq
                          (resp-headers
                            (vary-add "X-Y"
                              (SrvResponse 200
                                (Cons (Pair "Vary" "origin, x-y") (Nil))
                                (BodyFull #x""))))
                          (Cons (Pair "Vary" "origin, x-y") (Nil)))
                        (Cons
                          (eq
                            (resp-headers
                              (vary-add "X-Y"
                                (SrvResponse 200
                                  (Cons (Pair "Vary" "Origin") (Nil))
                                  (BodyFull #x""))))
                            (Cons (Pair "Vary" "Origin, X-Y") (Nil)))
                          (Nil))))))))))))))
