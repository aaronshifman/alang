(namespace list)
(def map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (let ((y (f x))) (Cons y (map f r)))))))
