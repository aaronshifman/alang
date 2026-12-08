(namespace hashtrie.internal)
(def set-child : (forall (k v) (-> (Pair Int (TrieNode k v)) (TrieNode k v) (! [] (Pair Int (TrieNode k v))))) (fn (p n) (match p ((Pair c _) (Pair c n)))))
