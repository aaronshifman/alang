(namespace int.internal)
(def pow-model (fn (b k) (fold (fn (acc _) (* acc b)) 1 (range 0 k))))
