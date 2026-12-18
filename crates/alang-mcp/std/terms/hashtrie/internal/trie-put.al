(namespace hashtrie.internal)
(def trie-put : (forall (k v)
                  (-> (TrieKeys k) k v (HashTrie k v) (! [] (HashTrie k v))))
  (fn (ks x y t)
    (match t
      ((TrieOf n root)
        (let ((h (hash-with ks x)))
          (match root
            ((None) (TrieOf 1 (Some (TrieLeaf h x y))))
            ((Some node)
              (match (put (matcher ks x) h x y masks node)
                ((Pair node2 new)
                  (TrieOf (if new (+ n 1) n) (Some node2)))))))))))
