(namespace set.internal)
(def sorted-dedup (fn (xs) (fold (fn (acc x) (insert x acc)) (Nil) xs)))
