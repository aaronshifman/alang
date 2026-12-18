(namespace hashtrie.internal)
(def hash-with : (forall (k) (-> (TrieKeys k) k (! [] Int)))
  (fn (ks x) (match ks ((TrieKeysOf h _) (* (h x) golden)))))
