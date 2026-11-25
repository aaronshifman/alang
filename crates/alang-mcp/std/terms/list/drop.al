(namespace list)
(def drop (fn (xs n) (if (<= n 0) xs (match xs ((Nil) (Nil)) ((Cons _ r) (drop r (- n 1)))))))
