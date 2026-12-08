(namespace hashmap)
(spec hm-clear : (forall (k v) (-> (HashMap k v) (! [st exn] Unit))) (prop empties (fn (kvs k v) (let ((m (hm-from-list (the (List (Pair Int Int)) kvs)))) (let ((done (hm-clear m))) (if (eq (hm-size m) 0) (let ((done (hm-put k v m))) (eq (hm-to-list m) (Cons (Pair k v) (Nil)))) false))))))
