(namespace task.internal)
(def closed-chan
  (fn (xs)
    (let ((c (chan (length xs)))) (let ((u (feed c xs)) (v (close c))) c))))
