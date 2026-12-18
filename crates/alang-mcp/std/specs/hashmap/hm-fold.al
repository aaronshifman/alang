(namespace hashmap)
(spec hm-fold : (forall (k v b e)
                  (-> (-> b k v (! e b))
                    b
                    (HashMap k v)
                    (! [st exn div | e] b)))
  (prop sum
    (fn (z kvs)
      (eq (hm-fold (fn (acc k v) (+ acc (- (* 3 k) v))) z (hm-from-list kvs))
        (fold (fn (acc p) (match p ((Pair k v) (+ acc (- (* 3 k) v)))))
          z
          (model kvs))))))
