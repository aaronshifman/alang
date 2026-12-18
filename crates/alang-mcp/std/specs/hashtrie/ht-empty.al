(namespace hashtrie)
(spec ht-empty : (forall (k v) (HashTrie k v))
  (prop empty
    (fn ()
      (if (eq (ht-size (the (HashTrie Int Int) ht-empty)) 0)
        (eq (ht-to-list (the (HashTrie Int Int) ht-empty)) (Nil))
        false))))
