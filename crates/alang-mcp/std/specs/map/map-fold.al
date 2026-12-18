(namespace map)
(spec map-fold : (forall (k v b e) (-> (-> b k v (! e b)) b (Map k v) (! e b)))
  (prop example
    (fn ()
      (eq
        (map-fold (fn (acc k v) (- (* acc 10) (+ k v)))
          0
          (MapNode 2 1 10 (MapLeaf) (MapNode 1 2 20 (MapLeaf) (MapLeaf))))
        -132)))
  (prop model
    (fn (z kvs)
      (eq (map-fold (fn (acc k v) (+ (* acc 7) (- k v))) z (map-from-list kvs))
        (fold (fn (acc p) (match p ((Pair k v) (+ (* acc 7) (- k v)))))
          z
          (alist-from-list kvs))))))
