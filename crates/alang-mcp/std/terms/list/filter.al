(namespace list)
(def filter : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (List a))))
  (fn (p xs)
    (match xs
      ((Nil) (Nil))
      ((Cons x r) (if (p x) (Cons x (filter p r)) (filter p r))))))
