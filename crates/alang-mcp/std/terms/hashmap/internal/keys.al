(namespace hashmap.internal)
(def keys : (forall (k) (Keys k))
  (KeysOf (fn (x) (hash x)) (fn (a b) (eq a b))))
