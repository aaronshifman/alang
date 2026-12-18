(namespace regex.internal)
(spec emit-rep : (-> Int Int Int Bool Ast (List Inst) (! [div] (List Inst)))
  (prop examples
    (fn ()
      (let ((a (ACat (Cons (lit false 97) (Cons (lit false 98) (Nil)))))
            (ia (ic 97))
            (ib (ic 98))
            (alt (AAlt (Cons (lit false 97) (Cons (lit false 98) (Nil)))))
            (opt (ARep 0 1 true (lit false 97)))
            (ia2 (ic 97)))
        (list.all (fn (x) x)
          (Cons
            (eq (emit-rep 3 0 0 true a (Cons (IMatch) (Nil)))
              (Cons (IMatch) (Nil)))
            (Cons
              (eq (reverse (emit-rep 2 0 -1 true (lit false 97) (Nil)))
                (Cons (ISplit 3 5) (Cons ia (Cons (IJmp 2) (Nil)))))
              (Cons
                (eq (reverse (emit-rep 3 2 -1 false a (Nil)))
                  (Cons ia
                    (Cons ib (Cons ia (Cons ib (Cons (ISplit 8 5) (Nil)))))))
                (Cons
                  (eq (reverse (emit-rep 3 0 -1 true opt (Nil)))
                    (Cons (ISplit 4 7)
                      (Cons (ISplit 5 6) (Cons ia2 (Cons (ISplit 4 7) (Nil))))))
                  (Cons
                    (eq (reverse (emit-rep 3 0 -1 false opt (Nil)))
                      (Cons (ISplit 7 4)
                        (Cons (ISplit 5 6)
                          (Cons ia2 (Cons (ISplit 7 4) (Nil))))))
                    (Cons
                      (eq (reverse (emit-rep 3 3 -1 true (lit false 97) (Nil)))
                        (Cons ia2
                          (Cons ia2 (Cons ia2 (Cons (ISplit 5 7) (Nil))))))
                      (Cons
                        (eq (reverse (emit-rep 5 2 -1 true alt (Nil)))
                          (Cons (ISplit 6 8)
                            (Cons ia
                              (Cons (IJmp 9)
                                (Cons ib
                                  (Cons (ISplit 10 12)
                                    (Cons ia
                                      (Cons (IJmp 13)
                                        (Cons ib
                                          (Cons (ISplit 9 14) (Nil)))))))))))
                        (Cons
                          (eq (reverse (emit-rep 3 0 -1 true alt (Nil)))
                            (Cons (ISplit 4 9)
                              (Cons (ISplit 5 7)
                                (Cons ia
                                  (Cons (IJmp 8)
                                    (Cons ib (Cons (IJmp 3) (Nil))))))))
                          (Cons
                            (eq (reverse (emit-rep 3 1 3 true a (Nil)))
                              (Cons ia
                                (Cons ib
                                  (Cons (ISplit 6 11)
                                    (Cons ia
                                      (Cons ib
                                        (Cons (ISplit 9 11)
                                          (Cons ia (Cons ib (Nil))))))))))
                            (Cons
                              (eq (reverse (emit-rep 3 2 3 true alt (Nil)))
                                (Cons (ISplit 4 6)
                                  (Cons ia
                                    (Cons (IJmp 7)
                                      (Cons ib
                                        (Cons (ISplit 8 10)
                                          (Cons ia
                                            (Cons (IJmp 11)
                                              (Cons ib
                                                (Cons (ISplit 12 16)
                                                  (Cons (ISplit 13 15)
                                                    (Cons ia
                                                      (Cons (IJmp 16)
                                                        (Cons ib
                                                          (Nil)))))))))))))))
                              (Cons
                                (eq (reverse (emit-rep 3 1 -1 false alt (Nil)))
                                  (Cons (ISplit 4 6)
                                    (Cons ia
                                      (Cons (IJmp 7)
                                        (Cons ib (Cons (ISplit 8 3) (Nil)))))))
                                (Nil)))))))))))))))))
