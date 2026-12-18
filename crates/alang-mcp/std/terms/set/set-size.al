(namespace set)
(def set-size : (forall (a) (-> (Set a) (! [] Int)))
  (fn (s) (match s ((SetOf m) (map-size m)))))
