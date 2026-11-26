(namespace task.internal)
(def rounds (fn (n k) (let ((m (max n 1))) (/ (+ k (- m 1)) m))))
