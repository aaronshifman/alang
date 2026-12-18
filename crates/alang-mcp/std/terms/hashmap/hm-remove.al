(namespace hashmap)
(def hm-remove : (forall (k v) (-> k (HashMap k v) (! [st exn div] Unit)))
  (fn (k m)
    (match m
      ((HashMapOf ks r)
        (let ((t (table m)))
          (match t
            ((TableOf live gone bits a)
              (let ((i (where ks t k (hash-with ks k))))
                (if (< i 0)
                  unit
                  (let ((done (array-set! i (SlotGone) a)))
                    (ref-set! (TableOf (- live 1) (+ gone 1) bits a)
                      r)))))))))))
