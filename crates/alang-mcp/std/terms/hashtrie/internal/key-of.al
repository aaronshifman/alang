(namespace hashtrie.internal)
(def key-of : (forall (k v) (-> (Pair k v) (! [] k)))
  (fn (p) (match p ((Pair k _) k))))
