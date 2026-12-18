(namespace hashmap)
(spec hm-update : (forall (k v e)
                    (-> (-> (Option v) (! e (Option v)))
                      k
                      (HashMap k v)
                      (! [st exn div | e] Unit)))
  (prop model
    (fn (kvs k)
      (let ((kvs (small kvs))
            (k (% k 5))
            (f
              (fn (o)
                (match o
                  ((Some v) (if (> v 0) (Some (- v 1)) (None)))
                  ((None) (Some 7))))))
        (let ((m (hm-from-list kvs)))
          (let ((done (hm-update f k m)))
            (eq (hm-to-sorted-list m)
              (map-to-list (map-update f k (map-from-list kvs))))))))))
