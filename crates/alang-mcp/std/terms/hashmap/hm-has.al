(namespace hashmap)
(def hm-has : (forall (k v) (-> k (HashMap k v) (! [st exn div] Bool)))
  (fn (k m)
    (match m
      ((HashMapOf ks _) (>= (where ks (table m) k (hash-with ks k)) 0)))))
