(namespace list)
(def all (fn (p xs) (match xs ((Nil) true) ((Cons x r) (if (p x) (all p r) false)))))
