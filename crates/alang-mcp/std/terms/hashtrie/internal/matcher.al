(namespace hashtrie.internal)
(def matcher : (forall (k) (-> (TrieKeys k) k (! [] (-> k (! [] Bool)))))
  (fn (ks x) (match ks ((TrieKeysOf _ e) (e x)))))
