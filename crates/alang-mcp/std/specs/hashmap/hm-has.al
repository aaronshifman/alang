(namespace hashmap)
(spec hm-has : (forall (k v) (-> k (HashMap k v) (! [st exn div] Bool)))
  (prop is-get
    (fn (kvs k)
      (let ((kvs (small kvs)) (k (% k 5)))
        (let ((m (hm-from-list kvs)))
          (eq (hm-has k m)
            (match (hm-get k m) ((Some _) true) ((None) false))))))))
