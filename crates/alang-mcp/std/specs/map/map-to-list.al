(namespace map)
(spec map-to-list : (forall (k v) (-> (Map k v) (! [] (List (Pair k v)))))
  (prop example
    (fn ()
      (eq
        (map-to-list
          (MapNode 2 1 10 (MapLeaf) (MapNode 1 2 20 (MapLeaf) (MapLeaf))))
        (Cons (Pair 1 10) (Cons (Pair 2 20) (Nil))))))
  (prop model
    (fn (kvs) (eq (map-to-list (map-from-list kvs)) (alist-from-list kvs)))))
