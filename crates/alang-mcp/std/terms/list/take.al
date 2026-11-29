(namespace list)
(def take (fn (n xs) (if (<= n 0) (Nil) (match xs ((Nil) (Nil)) ((Cons x r) (Cons x (take (- n 1) r)))))))
