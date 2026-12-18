(namespace map)
(spec map-from-list : (forall (k v) (-> (List (Pair k v)) (! [] (Map k v))))
  (prop later-wins
    (fn ()
      (eq
        (map-to-list
          (map-from-list
            (Cons (Pair 1 1) (Cons (Pair 2 2) (Cons (Pair 1 3) (Nil))))))
        (Cons (Pair 1 3) (Cons (Pair 2 2) (Nil))))))
  (prop small
    (fn (kvs)
      (let ((kvs (small kvs)))
        (agrees (map-from-list kvs) (alist-from-list kvs))))))
