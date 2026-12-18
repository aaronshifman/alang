(namespace hashmap.internal)
(def hash-with : (forall (k) (-> (Keys k) k (! [] Int)))
  (fn (ks x) (match ks ((KeysOf h _) (* (h x) golden)))))
