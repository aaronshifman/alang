(namespace hashtrie.internal)
(def root : (forall (k v) (-> (HashTrie k v) (! [] (Option (TrieNode k v)))))
  (fn (t) (match t ((TrieOf _ r) r))))
