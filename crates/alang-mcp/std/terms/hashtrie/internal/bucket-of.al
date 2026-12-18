(namespace hashtrie.internal)
(def bucket-of : (forall (k v) (-> Int (List (Pair k v)) (! [] (TrieNode k v))))
  (fn (h kvs)
    (match kvs
      ((Nil) (TrieBucket h kvs))
      ((Cons (Pair x y) r)
        (match r ((Nil) (TrieLeaf h x y)) ((Cons _ _) (TrieBucket h kvs)))))))
