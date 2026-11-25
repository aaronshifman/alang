(namespace map.internal)
(def heavy (fn (a b) (if (> a (* 3 b)) (>= a 2) false)))
