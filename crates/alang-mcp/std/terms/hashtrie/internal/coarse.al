(namespace hashtrie.internal)
(def coarse : (TrieKeys Int)
  (TrieKeysOf (fn (x) (bit-and x 1))
    (fn (a b) (eq (bit-and a 3) (bit-and b 3)))))
