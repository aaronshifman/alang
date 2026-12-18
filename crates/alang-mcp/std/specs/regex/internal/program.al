(namespace regex.internal)
(spec program : (-> Ast (! [] (List Inst)))
  (prop examples
    (fn ()
      (list.all (fn (x) x)
        (Cons
          (eq (program (lit false 97))
            (Cons (ISave 0)
              (Cons (ic 97) (Cons (ISave 1) (Cons (IMatch) (Nil))))))
          (Cons
            (eq (program (AEmpty))
              (Cons (ISave 0) (Cons (ISave 1) (Cons (IMatch) (Nil)))))
            (Cons
              (eq (program (ARep 0 -1 true (lit false 97)))
                (Cons (ISave 0)
                  (Cons (ISplit 2 4)
                    (Cons (ic 97)
                      (Cons (IJmp 1) (Cons (ISave 1) (Cons (IMatch) (Nil))))))))
              (Cons
                (eq (program (AGroup 1 (lit false 97)))
                  (Cons (ISave 0)
                    (Cons (ISave 2)
                      (Cons (ic 97)
                        (Cons (ISave 3)
                          (Cons (ISave 1) (Cons (IMatch) (Nil))))))))
                (Nil)))))))))
