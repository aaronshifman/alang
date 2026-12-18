(namespace regex.internal)
(def cat : (-> (List Ast) (! [] Ast))
  (fn (xs)
    (match xs
      ((Nil) (AEmpty))
      ((Cons x r) (match r ((Nil) x) ((Cons _ _) (ACat xs)))))))
