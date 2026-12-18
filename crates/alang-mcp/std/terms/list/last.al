(namespace list)
(def last : (forall (a) (-> (List a) (! [] (Option a))))
  (fn (xs)
    (match xs
      ((Nil) (None))
      ((Cons x r) (match r ((Nil) (Some x)) ((Cons _ _) (last r)))))))
