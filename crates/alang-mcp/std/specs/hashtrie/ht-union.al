(namespace hashtrie)
(spec ht-union : (forall (k v)
                   (-> (HashTrie k v) (HashTrie k v) (! [] (HashTrie k v))))
  (prop model
    (fn (as bs)
      (let ((as (small as)) (bs (small bs)))
        (eq (ht-to-sorted-list (ht-union (ht-from-list as) (ht-from-list bs)))
          (model (append as (model bs)))))))
  (prop second-wins
    (fn ()
      (eq
        (ht-get 1
          (ht-union (ht-from-list (Cons (Pair 1 1) (Nil)))
            (ht-from-list (Cons (Pair 1 2) (Nil)))))
        (Some 2)))))
