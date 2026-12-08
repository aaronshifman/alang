(namespace hashtrie.internal)
(def remove-here : (forall (k v) (-> (-> k (! [] Bool)) (TrieNode k v) (! [] (Option (Option (TrieNode k v)))))) (fn (hit node) (match node ((TrieBucket h kvs) (match (bucket-remove hit kvs) ((None) (None)) ((Some kvs2) (Some (Some (bucket-of h kvs2)))))) ((TrieLeaf _ _ _) (None)) ((TrieBranch _) (None)))))
