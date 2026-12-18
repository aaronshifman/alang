(namespace hashtrie.internal)
(def walk : (forall (k v)
              (-> (TrieNode k v) (List (Pair k v)) (! [] (List (Pair k v)))))
  (fn (node acc)
    (match node
      ((TrieLeaf _ x y) (Cons (Pair x y) acc))
      ((TrieBucket _ kvs) (append kvs acc))
      ((TrieBranch cs) (walk-in cs acc)))))
