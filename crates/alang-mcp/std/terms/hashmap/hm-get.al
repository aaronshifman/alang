(namespace hashmap)
(def hm-get : (forall (k v) (-> k (HashMap k v) (! [st exn div] (Option v))))
  (fn (k m)
    (match m
      ((HashMapOf ks _)
        (let ((t (table m)))
          (match t
            ((TableOf _ _ _ a)
              (let ((i (where ks t k (hash-with ks k))))
                (if (< i 0)
                  (None)
                  (match (array-get i a)
                    ((SlotFull _ _ v) (Some v))
                    (_ (None))))))))))))
