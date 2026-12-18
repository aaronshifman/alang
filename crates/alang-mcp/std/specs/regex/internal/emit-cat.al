(namespace regex.internal)
(spec emit-cat : (-> Int (List Ast) (List Inst) (! [div] (List Inst)))
  (prop examples
    (fn ()
      (list.all (fn (x) x)
        (Cons
          (eq (emit-cat 5 (Nil) (Cons (IMatch) (Nil))) (Cons (IMatch) (Nil)))
          (Cons
            (eq
              (reverse
                (emit-cat 5
                  (Cons (ARep 0 -1 true (lit false 97))
                    (Cons (ARep 0 1 true (lit false 98)) (Nil)))
                  (Nil)))
              (Cons (ISplit 6 8)
                (Cons (ic 97)
                  (Cons (IJmp 5) (Cons (ISplit 9 10) (Cons (ic 98) (Nil)))))))
            (Nil)))))))
