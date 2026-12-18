(namespace hashmap.internal)
(def rebuild : (forall (k v)
                 (-> Int
                   (Array (HashSlot k v))
                   Int
                   (! [st exn div] (HashTable k v))))
  (fn (bits a live)
    (let ((b (array-new (shift-left bits 1) (SlotEmpty))))
      (let ((done (move a 0 b bits (mask b)))) (TableOf live 0 bits b)))))
