(namespace map)
(def map-values : (forall (k v) (-> (Map k v) (! [] (List v))))
  (fn (m) (values (Nil) m)))
