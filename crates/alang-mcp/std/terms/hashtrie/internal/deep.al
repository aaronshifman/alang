(namespace hashtrie.internal)
(def deep : (TrieKeys Int)
  (TrieKeysOf
    (fn (x)
      (* (+ -3523014627193176576 (+ (bit-and x 7) (* 8 (bit-and x 4))))
        2812876173790338467))
    (fn (a b) (eq a b))))
