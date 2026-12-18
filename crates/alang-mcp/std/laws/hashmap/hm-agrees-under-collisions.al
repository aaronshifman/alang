(namespace hashmap)
(law hm-agrees-under-collisions
  (fn (xs) (run-ops (KeysOf (fn (x) (bit-and x 1)) (fn (a b) (eq a b))) xs)))
