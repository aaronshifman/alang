(namespace random.internal)
(def draw-within : (-> Gen Int Int (! [exn div] (Pair Int Gen))) (fn (g lo hi) (match (next g) ((Pair v g2) (if (if (<= lo v) (<= v hi) false) (Pair v g2) (draw-within g2 lo hi))))))
