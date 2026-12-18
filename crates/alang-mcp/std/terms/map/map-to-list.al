(namespace map)
(def map-to-list : (forall (k v) (-> (Map k v) (! [] (List (Pair k v)))))
  (fn (m) (to-list (Nil) m)))
