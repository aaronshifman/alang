(namespace hashtrie)
(spec ht-fold : (forall (k v b e)
                  (-> (-> b k v (! e b)) b (HashTrie k v) (! e b)))
  (prop sum
    (fn (z kvs)
      (eq (ht-fold (fn (acc k v) (+ acc (- (* 3 k) v))) z (ht-from-list kvs))
        (fold (fn (acc p) (match p ((Pair k v) (+ acc (- (* 3 k) v)))))
          z
          (model kvs))))))
