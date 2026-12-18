(namespace hashmap)
(spec hm-from-list : (forall (k v)
                       (-> (List (Pair k v)) (! [st exn div] (HashMap k v))))
  (prop later-wins
    (fn ()
      (eq
        (hm-to-sorted-list
          (hm-from-list
            (Cons (Pair 1 1) (Cons (Pair 2 2) (Cons (Pair 1 3) (Nil))))))
        (Cons (Pair 1 3) (Cons (Pair 2 2) (Nil))))))
  (prop model
    (fn (kvs) (eq (hm-to-sorted-list (hm-from-list kvs)) (model kvs)))))
