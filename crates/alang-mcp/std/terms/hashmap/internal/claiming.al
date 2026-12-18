(namespace hashmap.internal)
(def claiming : (-> Int Int Int (! [st exn] (HashTable Int Int)))
  (fn (live gone bits)
    (TableOf live gone bits (array-new (shift-left bits 1) (SlotEmpty)))))
