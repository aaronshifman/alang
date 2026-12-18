(namespace hashmap.internal)
(def same : (forall (k) (-> (Keys k) k k (! [] Bool)))
  (fn (ks a b) (match ks ((KeysOf _ e) (e a b)))))
