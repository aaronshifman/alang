(namespace regex.internal)
(spec cat : (-> (List Ast) (! [] Ast))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (eq (cat (Nil)) (AEmpty))
          (Cons (eq (cat (Cons (AAssert 0) (Nil))) (AAssert 0))
            (Cons
              (eq (cat (Cons (AAssert 0) (Cons (AAssert 1) (Nil))))
                (ACat (Cons (AAssert 0) (Cons (AAssert 1) (Nil)))))
              (Nil))))))))
