(namespace task.internal)
(def timed
  (fn (t) (let ((t0 (now-ms))) (let ((x (t))) (Pair (- (now-ms) t0) x)))))
