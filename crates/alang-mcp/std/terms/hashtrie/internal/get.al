(namespace hashtrie.internal)
(def get : (forall (k v) (-> (-> k (! [] Bool)) Int (List Int) (TrieNode k v) (! [] (Option v)))) (fn (hit h ms node) (match node ((TrieLeaf _ k2 y) (if (hit k2) (Some y) (None))) ((TrieBucket _ kvs) (lookup hit kvs)) ((TrieBranch cs) (get-in hit h (drop 1 ms) (chunk h ms) cs)))))
