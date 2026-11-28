(namespace http.internal)
(def folded? (fn (l) (if (> (bytes-length l) 0) (let ((k (bytes-get l 0))) (if (eq k 32) true (eq k 9))) false)))
