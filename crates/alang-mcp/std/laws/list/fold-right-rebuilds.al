(namespace list)
(law fold-right-rebuilds
  (fn (xs) (eq (fold-right (fn (x acc) (Cons x acc)) (Nil) xs) xs)))
