(namespace random)
(def random-int : (-> Int Int Gen (! [exn] (Pair Int Gen))) (fn (lo hi g) (let ((a (min lo hi)) (b (max lo hi))) (let ((span (- b a))) (if (if (<= 0 span) (< span int-max) false) (let ((n (+ span 1))) (draw-below g a n (limit n))) (draw-within g a b))))))
