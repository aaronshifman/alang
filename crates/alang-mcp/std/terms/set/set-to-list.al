(namespace set)
(def set-to-list : (forall (a) (-> (Set a) (! [] (List a))))
  (fn (s) (match s ((SetOf m) (map-keys m)))))
