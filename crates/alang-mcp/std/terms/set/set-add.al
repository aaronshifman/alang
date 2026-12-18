(namespace set)
(def set-add : (forall (a) (-> a (Set a) (! [] (Set a))))
  (fn (x s) (match s ((SetOf m) (SetOf (map-put x unit m))))))
