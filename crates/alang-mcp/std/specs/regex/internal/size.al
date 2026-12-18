(namespace regex.internal)
(spec size : (-> Ast (! [] Int))
  (prop emits
    (fn (x y z)
      (let ((a (lit false (gen-scalar x)))
            (lo (abs (% y 4)))
            (k (abs (% z 3)))
            (ast
              (ACat
                (Cons
                  (ARep lo
                    (+ lo k)
                    (eq (% y 2) 0)
                    (AAlt
                      (Cons a
                        (Cons (AGroup 1 (ARep 0 -1 (eq k 1) a))
                          (Cons (AEmpty) (Nil))))))
                  (Cons (AAssert 0)
                    (Cons (ARep k -1 false (ACat (Cons a (Cons a (Nil)))))
                      (Nil)))))))
        (eq (length (emit 0 ast (Nil))) (size ast)))))
  (prop examples
    (fn ()
      (let ((a (lit false 97)))
        (let ((big
                (ARep 1000 1000 true (ARep 1000 1000 true (ARep 2 2 true a)))))
          (eq
            (map size
              (Cons (AEmpty)
                (Cons a
                  (Cons (AAssert 2)
                    (Cons (ACat (Nil))
                      (Cons (ACat (Cons a (Cons (AAssert 0) (Nil))))
                        (Cons (AAlt (Cons a (Cons a (Nil))))
                          (Cons (AAlt (Cons a (Cons (AEmpty) (Cons a (Nil)))))
                            (Cons (ARep 0 -1 true a)
                              (Cons (ARep 1 -1 true a)
                                (Cons (ARep 0 1 true a)
                                  (Cons (ARep 2 4 true a)
                                    (Cons (ARep 3 -1 true a)
                                      (Cons (ARep 0 -1 true (AEmpty))
                                        (Cons (ARep 0 0 true a)
                                          (Cons (ARep 3 3 true a)
                                            (Cons (AGroup 1 a)
                                              (Cons
                                                (ARep 1000
                                                  1000
                                                  true
                                                  (ARep 1000 1000 true a))
                                                (Cons big
                                                  (Cons (AGroup 1 big)
                                                    (Cons
                                                      (ACat
                                                        (Cons big
                                                          (Cons a (Nil))))
                                                      (Cons
                                                        (AAlt
                                                          (Cons big
                                                            (Cons a (Nil))))
                                                        (Nil)))))))))))))))))))))))
            (Cons 0
              (Cons 1
                (Cons 1
                  (Cons 0
                    (Cons 2
                      (Cons 4
                        (Cons 6
                          (Cons 3
                            (Cons 2
                              (Cons 2
                                (Cons 6
                                  (Cons 4
                                    (Cons 2
                                      (Cons 0
                                        (Cons 3
                                          (Cons 3
                                            (Cons 1000000
                                              (Cons 1000000
                                                (Cons 1000000
                                                  (Cons 1000000
                                                    (Cons 1000000
                                                      (Nil))))))))))))))))))))))))))))
