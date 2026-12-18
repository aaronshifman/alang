(namespace map)
(def map-has : (forall (k v) (-> k (Map k v) (! [] Bool)))
  (fn (k m) (match (map-get k m) ((None) false) ((Some _) true))))
