(namespace hashtrie)
(data (TrieKeys k) (opaque)
  (TrieKeysOf (-> k (! [] Int)) (-> k (! [] (-> k (! [] Bool))))))
