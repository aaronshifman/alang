(namespace hashtrie)
(def ht-map : (forall (k v w e)
                (-> (-> v (! e w)) (HashTrie k v) (! e (HashTrie k w))))
  (fn (f t)
    (match t
      ((TrieOf n root)
        (TrieOf n
          (match root
            ((None) (None))
            ((Some node) (Some (map-node f node)))))))))
