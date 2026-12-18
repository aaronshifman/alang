(namespace hashmap.internal)
(def capacity : (forall (k v) (-> (HashMap k v) (! [st exn div] Int)))
  (fn (m) (match (table m) ((TableOf _ _ bits _) (shift-left bits 1)))))
