(namespace hashmap)
(spec hm-get : (forall (k v) (-> k (HashMap k v) (! [st exn div] (Option v))))
  (prop examples
    (fn ()
      (let ((m
              (hm-from-list
                (Cons (Pair -4611686018427387904 1)
                  (Cons (Pair 4611686018427387903 2) (Nil))))))
        (if (eq (hm-get -4611686018427387904 m) (Some 1))
          (if (eq (hm-get 4611686018427387903 m) (Some 2))
            (eq (hm-get 0 m) (None))
            false)
          false))))
  (prop present
    (fn (as k v bs)
      (let ((kvs (the (List (Pair Int Int)) (append as (Cons (Pair k v) bs)))))
        (eq (hm-get k (hm-from-list kvs)) (map-get k (map-from-list kvs))))))
  (prop small
    (fn (kvs k)
      (let ((kvs (small kvs)) (k (% k 5)))
        (eq (hm-get k (hm-from-list kvs)) (map-get k (map-from-list kvs)))))))
