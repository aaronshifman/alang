(namespace list)
(def filter (fn (p xs) (match xs ((Nil) (Nil)) ((Cons x r) (if (p x) (Cons x (filter p r)) (filter p r))))))
