(namespace hashmap)
(def hm-from-list : (forall (k v)
                      (-> (List (Pair k v)) (! [st exn div] (HashMap k v))))
  (fn (kvs)
    (let ((m (hm-new)))
      (let ((done
              (fold (fn (u p) (match p ((Pair k v) (hm-put k v m)))) unit kvs)))
        m))))
