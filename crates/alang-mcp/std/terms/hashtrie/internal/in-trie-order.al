(namespace hashtrie.internal)
(def in-trie-order : (-> (TrieKeys Int) (List (Pair Int Int)) (! [] Bool))
  (fn (ks kvs)
    (match kvs
      ((Nil) true)
      ((Cons (Pair x _) r)
        (match r
          ((Nil) true)
          ((Cons (Pair y _) _)
            (if (<= (hash-with ks x) (hash-with ks y))
              (in-trie-order ks r)
              false)))))))
