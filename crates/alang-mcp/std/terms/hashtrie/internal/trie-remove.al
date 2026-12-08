(namespace hashtrie.internal)
(def trie-remove : (forall (k v) (-> (hashtrie.Keys k) k (HashTrie k v) (! [] (HashTrie k v)))) (fn (ks x t) (match t ((TrieOf n root) (match root ((None) t) ((Some node) (match (remove (matcher ks x) (hash-with ks x) masks node) ((None) t) ((Some root2) (TrieOf (- n 1) root2)))))))))
