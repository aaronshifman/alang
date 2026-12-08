(namespace hashtrie.internal)
(def keys : (forall (k) (hashtrie.Keys k)) (hashtrie.KeysOf (fn (x) (hash x)) (fn (a b) (eq a b))))
