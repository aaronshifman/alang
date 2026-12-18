(namespace hashtrie)
(spec ht-from-list : (forall (k v) (-> (List (Pair k v)) (! [] (HashTrie k v))))
  (prop later-wins
    (fn ()
      (eq
        (ht-to-sorted-list
          (ht-from-list
            (Cons (Pair 1 1) (Cons (Pair 2 2) (Cons (Pair 1 3) (Nil))))))
        (Cons (Pair 1 3) (Cons (Pair 2 2) (Nil))))))
  (prop model
    (fn (kvs) (eq (ht-to-sorted-list (ht-from-list kvs)) (model kvs)))))
