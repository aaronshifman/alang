(namespace list)
(def any (fn (p xs) (match xs ((Nil) false) ((Cons x r) (if (p x) true (any p r))))))
