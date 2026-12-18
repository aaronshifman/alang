(namespace map)
(spec map-size : (forall (k v) (-> (Map k v) (! [] Int)))
  (prop example
    (fn ()
      (eq
        (map-size
          (MapNode 2 1 10 (MapLeaf) (MapNode 1 2 20 (MapLeaf) (MapLeaf))))
        2)))
  (prop model
    (fn (kvs)
      (eq (map-size (map-from-list kvs)) (length (alist-from-list kvs))))))
