(namespace hashmap)
(law hm-fold-folds-a-snapshot
  (fn (kvs)
    (let ((m (hm-from-list kvs)))
      (if (eq
            (hm-fold (fn (acc k v) (let ((done (hm-remove k m))) (+ acc 1)))
              0
              m)
            (length (model kvs)))
        (eq (hm-size m) 0)
        false))))
