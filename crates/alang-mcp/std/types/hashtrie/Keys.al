(namespace hashtrie)
(data (Keys k) (opaque) (KeysOf (-> k (! [] Int)) (-> k (! [] (-> k (! [] Bool))))))
