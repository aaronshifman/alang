(namespace http.internal)
(def backoff : (-> Int (! [] Int)) (fn (d) (if (<= d 0) 10 (min 1000 (* 2 d)))))
