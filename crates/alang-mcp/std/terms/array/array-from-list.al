(namespace array)
(def array-from-list (fn (xs) (match xs ((Nil) (None)) ((Cons x r) (let ((a (array-new 1 x))) (let ((u (fold (fn (v y) (array-push! y a)) unit r))) (Some a)))))))
