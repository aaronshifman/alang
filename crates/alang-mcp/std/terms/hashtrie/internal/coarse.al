(namespace hashtrie.internal)
(def coarse : (hashtrie.Keys Int) (hashtrie.KeysOf (fn (x) (bit-and x 1)) (fn (a b) (eq (bit-and a 3) (bit-and b 3)))))
