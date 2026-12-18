(namespace list)
(def sort : (forall (a) (-> (List a) (! [] (List a))))
  (fn (xs) (sort-by (fn (x) x) xs)))
