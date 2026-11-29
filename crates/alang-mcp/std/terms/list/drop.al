(namespace list)
(def drop (fn (n xs) (if (<= n 0) xs (match xs ((Nil) (Nil)) ((Cons _ r) (drop (- n 1) r))))))
