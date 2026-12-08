(namespace hashtrie.internal)
(def trie-get : (forall (k v) (-> (hashtrie.Keys k) k (HashTrie k v) (! [] (Option v)))) (fn (ks x t) (match t ((TrieOf _ root) (match root ((None) (None)) ((Some n) (get (matcher ks x) (hash-with ks x) masks n)))))))
