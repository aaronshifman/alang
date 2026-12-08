(namespace hashmap.internal)
(def keys : (forall (k) (hashmap.Keys k)) (hashmap.KeysOf (fn (x) (hash x)) (fn (a b) (eq a b))))
