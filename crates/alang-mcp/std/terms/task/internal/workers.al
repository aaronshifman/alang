(namespace task.internal)
(def workers (fn (n) (- (% (abs n) 6) 1)))
