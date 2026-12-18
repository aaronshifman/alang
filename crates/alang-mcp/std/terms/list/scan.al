(namespace list)
(def scan : (forall (a b e) (-> (-> b a (! e b)) b (List a) (! e (List b))))
  (fn (f acc xs)
    (Cons acc
      (match xs
        ((Nil) (Nil))
        ((Cons x r) (let ((b (f acc x))) (scan f b r)))))))
