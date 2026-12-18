(namespace regex.internal)
(def program : (-> Ast (! [] (List Inst)))
  (fn (ast)
    (reverse
      (Cons (IMatch) (Cons (ISave 1) (emit 1 ast (Cons (ISave 0) (Nil))))))))
