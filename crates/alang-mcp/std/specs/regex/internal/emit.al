(namespace regex.internal)
(spec emit : (-> Int Ast (List Inst) (! [div] (List Inst)))
  (prop examples
    (fn ()
      (let ((a (lit false 97))
            (b (lit false 98))
            (c (lit false 99))
            (ia (ic 97))
            (ib (ic 98))
            (ic (ic 99))
            (e (fn (pc x) (reverse (emit pc x (Nil))))))
        (list.all (fn (x) x)
          (Cons (eq (e 3 (AEmpty)) (Nil))
            (Cons (eq (e 3 a) (Cons ia (Nil)))
              (Cons
                (eq (emit 3 a (Cons (IMatch) (Nil)))
                  (Cons ia (Cons (IMatch) (Nil))))
                (Cons (eq (e 3 (AAssert 1)) (Cons (IAssert 1) (Nil)))
                  (Cons
                    (eq (e 3 (ACat (Cons a (Cons b (Nil)))))
                      (Cons ia (Cons ib (Nil))))
                    (Cons
                      (eq (e 1 (AAlt (Cons a (Cons b (Nil)))))
                        (Cons (ISplit 2 4)
                          (Cons ia (Cons (IJmp 5) (Cons ib (Nil))))))
                      (Cons
                        (eq (e 0 (AAlt (Cons a (Cons b (Cons c (Nil))))))
                          (Cons (ISplit 1 3)
                            (Cons ia
                              (Cons (IJmp 7)
                                (Cons (ISplit 4 6)
                                  (Cons ib (Cons (IJmp 7) (Cons ic (Nil)))))))))
                        (Cons
                          (eq (e 2 (ARep 0 -1 true a))
                            (Cons (ISplit 3 5) (Cons ia (Cons (IJmp 2) (Nil)))))
                          (Cons
                            (eq (e 2 (ARep 0 -1 false a))
                              (Cons (ISplit 5 3)
                                (Cons ia (Cons (IJmp 2) (Nil)))))
                            (Cons
                              (eq (e 0 (ARep 1 -1 true a))
                                (Cons ia (Cons (ISplit 0 2) (Nil))))
                              (Cons
                                (eq (e 0 (ARep 2 4 true a))
                                  (Cons ia
                                    (Cons ia
                                      (Cons (ISplit 3 6)
                                        (Cons ia
                                          (Cons (ISplit 5 6)
                                            (Cons ia (Nil))))))))
                                (Cons
                                  (eq (e 0 (ARep 0 2 false a))
                                    (Cons (ISplit 4 1)
                                      (Cons ia
                                        (Cons (ISplit 4 3) (Cons ia (Nil))))))
                                  (Cons (eq (e 0 (ARep 0 0 true a)) (Nil))
                                    (Cons
                                      (eq
                                        (e 0
                                          (ARep 2
                                            2
                                            true
                                            (ACat (Cons a (Cons b (Nil))))))
                                        (Cons ia
                                          (Cons ib (Cons ia (Cons ib (Nil))))))
                                      (Cons
                                        (eq
                                          (e 4
                                            (AGroup 2
                                              (ACat (Cons a (Cons b (Nil))))))
                                          (Cons (ISave 4)
                                            (Cons ia
                                              (Cons ib
                                                (Cons (ISave 5) (Nil))))))
                                        (Cons
                                          (eq
                                            (e 4 (AGroup 1 (ARep 0 -1 true a)))
                                            (Cons (ISave 2)
                                              (Cons (ISplit 6 8)
                                                (Cons ia
                                                  (Cons (IJmp 5)
                                                    (Cons (ISave 3) (Nil)))))))
                                          (Cons
                                            (eq
                                              (e 0
                                                (ACat
                                                  (Cons (ARep 0 1 true a)
                                                    (Cons
                                                      (AAlt
                                                        (Cons b (Cons c (Nil))))
                                                      (Nil)))))
                                              (Cons (ISplit 1 2)
                                                (Cons ia
                                                  (Cons (ISplit 3 5)
                                                    (Cons ib
                                                      (Cons (IJmp 6)
                                                        (Cons ic (Nil))))))))
                                            (Nil)))))))))))))))))))))))
