(namespace list)
(def nth (fn (i xs) (match xs ((Nil) (None)) ((Cons x r) (if (eq i 0) (Some x) (nth (- i 1) r))))))
