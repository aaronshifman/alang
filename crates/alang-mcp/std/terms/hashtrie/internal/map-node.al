(namespace hashtrie.internal)
(def map-node : (forall (k v w e)
                  (-> (-> v (! e w)) (TrieNode k v) (! e (TrieNode k w))))
  (fn (f node)
    (match node
      ((TrieLeaf h x y) (TrieLeaf h x (f y)))
      ((TrieBucket h kvs)
        (TrieBucket h (map (fn (p) (match p ((Pair x y) (Pair x (f y))))) kvs)))
      ((TrieBranch cs) (TrieBranch (map-in f cs))))))
