(namespace regex.internal)
(spec emit-opt : (-> Int Int Bool Ast Int (List Inst) (! [div] (List Inst)))
  (prop examples
    (fn ()
      (let ((a (lit false 97)) (ia (ic 97)) (m (Cons (IMatch) (Nil))))
        (list.all (fn (x) x)
          (Cons (eq (emit-opt 3 0 true a 9 m) m)
            (Cons (eq (emit-opt 3 -1 true a 9 m) m)
              (Cons
                (eq (emit-opt 3 1 true a 9 m) (Cons ia (Cons (ISplit 4 9) m)))
                (Cons
                  (eq (reverse (emit-opt 3 2 false (AGroup 1 a) 11 (Nil)))
                    (Cons (ISplit 11 4)
                      (Cons (ISave 2)
                        (Cons ia
                          (Cons (ISave 3)
                            (Cons (ISplit 11 8)
                              (Cons (ISave 2)
                                (Cons ia (Cons (ISave 3) (Nil))))))))))
                  (Cons
                    (eq
                      (reverse (emit-opt 3 2 true (ARep 0 -1 true a) 11 (Nil)))
                      (Cons (ISplit 4 11)
                        (Cons (ISplit 5 7)
                          (Cons ia
                            (Cons (IJmp 4)
                              (Cons (ISplit 8 11)
                                (Cons (ISplit 9 11)
                                  (Cons ia (Cons (IJmp 8) (Nil))))))))))
                    (Nil)))))))))))
