(namespace hashtrie.internal)
(def valid : (forall (v) (-> (TrieKeys Int) (HashTrie Int v) (! [] Bool)))
  (fn (ks t)
    (match t
      ((TrieOf n root)
        (if (eq n (length (ht-to-list t)))
          (match root ((None) (eq n 0)) ((Some node) (node-ok ks (Nil) node)))
          false)))))
