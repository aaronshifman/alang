(namespace list)
(def nth (fn (xs i) (match xs ((Nil) (None)) ((Cons x r) (if (eq i 0) (Some x) (nth r (- i 1)))))))
