(namespace hashmap.internal)
(def insert-fresh : (forall (k v)
                      (-> (Ref (HashTable k v))
                        (HashTable k v)
                        Int
                        k
                        v
                        (! [st exn div] Unit)))
  (fn (r t h x y)
    (match t
      ((TableOf live gone bits a)
        (let ((i (free a (mask a) (home bits h))))
          (let ((was-gone (match (array-get i a) ((SlotGone) true) (_ false))))
            (let ((done (array-set! i (SlotFull h x y) a)))
              (ref-set!
                (TableOf (+ live 1) (if was-gone (- gone 1) gone) bits a)
                r))))))))
