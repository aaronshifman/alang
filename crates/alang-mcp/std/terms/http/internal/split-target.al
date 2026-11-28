(namespace http.internal)
(def split-target (fn (pq) (match (string-find pq "?") ((Some i) (Pair (substring pq 0 i) (substring pq (+ i 1) (string-length pq)))) ((None) (Pair pq "")))))
