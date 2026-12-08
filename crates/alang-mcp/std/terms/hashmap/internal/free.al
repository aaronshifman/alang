(namespace hashmap.internal)
(def free : (forall (k v) (-> (Array (HashSlot k v)) Int Int (! [st exn div] Int))) (fn (a mask i) (match (array-get i a) ((SlotFull _ _ _) (free a mask (bit-and (+ i 1) mask))) (_ i))))
