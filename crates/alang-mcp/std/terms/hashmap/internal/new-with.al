(namespace hashmap.internal)
(def new-with : (forall (k v) (-> (hashmap.Keys k) (! [st exn] (HashMap k v)))) (fn (ks) (HashMapOf ks (ref (empty-table)))))
