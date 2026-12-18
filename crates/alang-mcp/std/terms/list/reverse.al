(namespace list)
(def reverse : (forall (a) (-> (List a) (! [] (List a))))
  (fn (xs) (fold (fn (acc x) (Cons x acc)) (Nil) xs)))
