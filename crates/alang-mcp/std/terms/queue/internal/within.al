(namespace queue.internal)
(def within : (-> Int Int (! [] Bool)) (fn (lf lr) (if (<= lf (+ (* 3 lr) 1)) (<= lr (+ (* 3 lf) 1)) false)))
