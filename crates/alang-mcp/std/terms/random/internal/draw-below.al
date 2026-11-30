(namespace random.internal)
(def draw-below : (-> Gen Int Int Int (! [exn div] (Pair Int Gen))) (fn (g lo n limit) (match (next g) ((Pair v g2) (let ((u (shift-right-logical 1 v))) (if (<= u limit) (Pair (+ lo (% u n)) g2) (draw-below g2 lo n limit)))))))
