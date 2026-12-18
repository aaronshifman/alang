(namespace hashmap.internal)
(def mask : (forall (k v) (-> (Array (HashSlot k v)) (! [st] Int)))
  (fn (a) (- (array-length a) 1)))
