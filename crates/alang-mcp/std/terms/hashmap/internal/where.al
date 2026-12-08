(namespace hashmap.internal)
(def where : (forall (k v) (-> (hashmap.Keys k) (HashTable k v) k Int (! [st exn div] Int))) (fn (ks t x h) (match t ((TableOf _ _ bits a) (find ks a (mask a) h x (home bits h))))))
