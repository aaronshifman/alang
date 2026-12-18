(namespace queue.internal)
(def balanced : (-> Int Int (! [] Bool))
  (fn (lf lr) (if (<= lf (+ (* 3 lr) 1)) (<= lr (+ (* 3 lf) 1)) false)))
