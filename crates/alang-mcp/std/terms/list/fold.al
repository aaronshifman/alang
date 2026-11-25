(namespace list)
(def fold (fn (f acc xs) (match xs ((Nil) acc) ((Cons x r) (fold f (f acc x) r)))))
