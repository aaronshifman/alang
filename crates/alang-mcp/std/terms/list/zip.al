(namespace list)
(def zip (fn (xs ys) (match xs ((Nil) (Nil)) ((Cons x r) (match ys ((Nil) (Nil)) ((Cons y s) (Cons (Pair x y) (zip r s))))))))
