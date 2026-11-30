(namespace list)
(def take : (forall (a) (-> Int (List a) (! [] (List a)))) (fn (n xs) (if (<= n 0) (Nil) (match xs ((Nil) (Nil)) ((Cons x r) (Cons x (take (- n 1) r)))))))
