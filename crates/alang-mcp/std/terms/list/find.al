(namespace list)
(def find (fn (p xs) (match xs ((Nil) (None)) ((Cons x r) (if (p x) (Some x) (find p r))))))
