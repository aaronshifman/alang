(namespace heap.internal)
(def by-compare : (forall (a) (-> a (! [] (-> a (! [] Int)))))
  (fn (x y) (compare x y)))
