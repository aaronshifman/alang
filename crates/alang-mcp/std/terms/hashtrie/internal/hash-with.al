(namespace hashtrie.internal)
(def hash-with : (forall (k) (-> (hashtrie.Keys k) k (! [] Int))) (fn (ks x) (match ks ((hashtrie.KeysOf h _) (* (h x) golden)))))
