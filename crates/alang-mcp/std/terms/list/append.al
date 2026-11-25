(namespace list)
(def append (fn (xs ys) (match xs ((Nil) ys) ((Cons x r) (Cons x (append r ys))))))
