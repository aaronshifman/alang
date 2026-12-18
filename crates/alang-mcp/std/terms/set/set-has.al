(namespace set)
(def set-has : (forall (a) (-> a (Set a) (! [] Bool)))
  (fn (x s) (match s ((SetOf m) (map-has x m)))))
