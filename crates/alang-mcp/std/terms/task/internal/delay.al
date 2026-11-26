(namespace task.internal)
(def delay (fn (k p) (match p ((Pair i y) (+ (* (abs (% y 50)) k) i)))))
