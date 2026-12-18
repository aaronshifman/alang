(namespace hashmap.internal)
(def reachable : (forall (k v)
                   (-> (Array (HashSlot k v))
                     Int
                     Int
                     Int
                     (! [st exn div] Bool)))
  (fn (a mask j i)
    (if (eq j i)
      true
      (match (array-get j a)
        ((SlotEmpty) false)
        (_ (reachable a mask (bit-and (+ j 1) mask) i))))))
