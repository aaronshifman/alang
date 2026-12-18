(namespace map)
(spec map-update : (forall (k v e)
                     (-> (-> (Option v) (! e (Option v)))
                       k
                       (Map k v)
                       (! e (Map k v))))
  (prop keeps
    (fn (kvs k)
      (let ((f (fn (o) (match o ((Some v) (Some (+ v 1))) ((None) (None))))))
        (agrees (map-update f k (map-from-list kvs))
          (alist-update f (alist-from-list kvs) k)))))
  (prop small
    (fn (kvs k)
      (let ((kvs (small kvs))
            (k (% k 5))
            (f
              (fn (o)
                (match o
                  ((Some v) (if (> v 0) (Some (- v 1)) (None)))
                  ((None) (Some 7))))))
        (agrees (map-update f k (map-from-list kvs))
          (alist-update f (alist-from-list kvs) k))))))
