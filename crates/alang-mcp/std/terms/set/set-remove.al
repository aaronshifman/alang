(namespace set)
(def set-remove : (forall (a) (-> a (Set a) (! [] (Set a))))
  (fn (x s) (match s ((SetOf m) (SetOf (map-remove x m))))))
