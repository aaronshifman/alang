(namespace float.internal)
(def same : (-> Float Float (! [] Bool))
  (fn (x y) (if (<=. x y) (<=. y x) false)))
