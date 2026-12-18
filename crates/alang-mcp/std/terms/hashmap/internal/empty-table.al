(namespace hashmap.internal)
(def empty-table : (forall (k v) (-> Unit (! [st exn] (HashTable k v))))
  (fn () (TableOf 0 0 3 (array-new 8 (SlotEmpty)))))
