(namespace hashmap.internal)
(def same : (forall (k) (-> (hashmap.Keys k) k k (! [] Bool))) (fn (ks a b) (match ks ((hashmap.KeysOf _ e) (e a b)))))
