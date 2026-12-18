(namespace hashmap.internal)
(def move : (forall (k v)
              (-> (Array (HashSlot k v))
                Int
                (Array (HashSlot k v))
                Int
                Int
                (! [st exn div] Unit)))
  (fn (a i b bits mask)
    (if (>= i (array-length a))
      unit
      (let ((done
              (match (array-get i a)
                ((SlotFull h x y)
                  (array-set! (free b mask (home bits h)) (SlotFull h x y) b))
                (_ unit))))
        (move a (+ i 1) b bits mask)))))
