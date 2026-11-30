(namespace http.internal)
(def split-target : (-> String (! [exn] (Pair String String))) (fn (pq) (match (string-find "?" pq) ((Some i) (Pair (substring 0 i pq) (substring (+ i 1) (string-length pq) pq))) ((None) (Pair pq "")))))
