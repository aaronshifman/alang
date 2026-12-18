(namespace hashtrie.internal)
(def colliding : (TrieKeys Int)
  (TrieKeysOf (fn (x) (bit-and x 3)) (fn (a b) (eq a b))))
