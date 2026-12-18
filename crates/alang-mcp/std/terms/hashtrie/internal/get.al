(namespace hashtrie.internal)
(def get : (forall (k v)
             (-> (-> k (! [] Bool))
               Int
               (List Int)
               (TrieNode k v)
               (! [] (Option v))))
  (fn (hit h ms node)
    (match node
      ((TrieLeaf _ k2 y) (if (hit k2) (Some y) (None)))
      ((TrieBucket _ kvs) (lookup hit kvs))
      ((TrieBranch cs)
        (match ms
          ((Nil) (None))
          ((Cons _ rest) (get-in hit h rest (chunk h ms) cs)))))))
