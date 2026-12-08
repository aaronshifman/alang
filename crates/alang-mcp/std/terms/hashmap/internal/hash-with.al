(namespace hashmap.internal)
(def hash-with : (forall (k) (-> (hashmap.Keys k) k (! [] Int))) (fn (ks x) (match ks ((hashmap.KeysOf h _) (* (h x) golden)))))
