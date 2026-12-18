(namespace hashmap.internal)
(def table : (forall (k v) (-> (HashMap k v) (! [st div] (HashTable k v))))
  (fn (m) (match m ((HashMapOf _ r) (ref-get r)))))
