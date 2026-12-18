(namespace hashtrie.internal)
(def keys : (forall (k) (TrieKeys k))
  (TrieKeysOf (fn (x) (hash x)) (fn (a b) (eq a b))))
