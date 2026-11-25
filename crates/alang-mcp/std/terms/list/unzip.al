(namespace list)
(def unzip (fn (ps) (match ps ((Nil) (Pair (Nil) (Nil))) ((Cons p r) (match p ((Pair x y) (match (unzip r) ((Pair xs ys) (Pair (Cons x xs) (Cons y ys))))))))))
