(namespace list)
(def map : (forall (a b e) (-> (-> a (! e b)) (List a) (! e (List b))))
  (fn (f xs)
    (match xs ((Nil) (Nil)) ((Cons x r) (let ((y (f x))) (Cons y (map f r)))))))
