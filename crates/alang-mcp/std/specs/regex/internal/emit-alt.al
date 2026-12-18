(namespace regex.internal)
(spec emit-alt : (-> Int (List Ast) (List Inst) (! [div] (List Inst)))
  (prop examples
    (fn ()
      (let ((a (AGroup 1 (lit false 97))) (b (lit false 98)))
        (list.all (fn (x) x)
          (Cons
            (eq (emit-alt 5 (Nil) (Cons (IMatch) (Nil))) (Cons (IMatch) (Nil)))
            (Cons
              (eq (emit-alt 5 (Cons b (Nil)) (Cons (IMatch) (Nil)))
                (Cons (ic 98) (Cons (IMatch) (Nil))))
              (Cons
                (eq
                  (reverse
                    (emit-alt 0 (Cons (ARep 0 -1 true b) (Cons b (Nil))) (Nil)))
                  (Cons (ISplit 1 5)
                    (Cons (ISplit 2 4)
                      (Cons (ic 98)
                        (Cons (IJmp 1) (Cons (IJmp 6) (Cons (ic 98) (Nil))))))))
                (Cons
                  (eq
                    (reverse
                      (emit-alt 5
                        (Cons a (Cons (AEmpty) (Cons b (Nil))))
                        (Nil)))
                    (Cons (ISplit 6 10)
                      (Cons (ISave 2)
                        (Cons (ic 97)
                          (Cons (ISave 3)
                            (Cons (IJmp 13)
                              (Cons (ISplit 11 12)
                                (Cons (IJmp 13) (Cons (ic 98) (Nil))))))))))
                  (Nil))))))))))
