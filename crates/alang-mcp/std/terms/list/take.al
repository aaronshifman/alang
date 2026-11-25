(namespace list)
(def take (fn (xs n) (if (<= n 0) (Nil) (match xs ((Nil) (Nil)) ((Cons x r) (Cons x (take r (- n 1))))))))
