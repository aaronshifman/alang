(namespace list)
(def reverse (fn (xs) (fold (fn (acc x) (Cons x acc)) (Nil) xs)))
