(namespace hashmap.internal)
(def find : (forall (k v)
              (-> (Keys k)
                (Array (HashSlot k v))
                Int
                Int
                k
                Int
                (! [st exn div] Int)))
  (fn (ks a mask h x i)
    (match (array-get i a)
      ((SlotEmpty) -1)
      ((SlotGone) (find ks a mask h x (bit-and (+ i 1) mask)))
      ((SlotFull h2 k2 _)
        (if (if (eq h h2) (same ks x k2) false)
          i
          (find ks a mask h x (bit-and (+ i 1) mask)))))))
