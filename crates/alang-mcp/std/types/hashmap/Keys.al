(namespace hashmap)
(data (Keys k) (opaque)
  (KeysOf (-> k (! [] Int)) (-> k (! [] (-> k (! [] Bool))))))
