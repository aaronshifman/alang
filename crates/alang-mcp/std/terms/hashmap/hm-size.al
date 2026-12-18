(namespace hashmap)
(def hm-size : (forall (k v) (-> (HashMap k v) (! [st exn div] Int)))
  (fn (m) (match (table m) ((TableOf live _ _ _) live))))
