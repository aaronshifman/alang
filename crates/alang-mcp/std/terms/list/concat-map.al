(namespace list)
(def concat-map (fn (f xs) (match xs ((Nil) (Nil)) ((Cons x r) (let ((ys (f x))) (append ys (concat-map f r)))))))
