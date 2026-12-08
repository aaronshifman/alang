(namespace hashtrie.internal)
(def colliding : (hashtrie.Keys Int) (hashtrie.KeysOf (fn (x) (bit-and x 3)) (fn (a b) (eq a b))))
