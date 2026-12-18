(namespace hashmap)
(def hm-put : (forall (k v) (-> k v (HashMap k v) (! [st exn div] Unit)))
  (fn (k v m)
    (match m
      ((HashMapOf ks r)
        (let ((t (table m)) (h (hash-with ks k)))
          (match t
            ((TableOf _ _ _ a)
              (let ((i (where ks t k h)))
                (if (>= i 0)
                  (match (array-get i a)
                    ((SlotFull _ k2 _) (array-set! i (SlotFull h k2 v) a))
                    (_ unit))
                  (insert-fresh r (reserve t) h k v))))))))))
