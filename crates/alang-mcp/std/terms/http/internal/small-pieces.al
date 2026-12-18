(namespace http.internal)
(def small-pieces
  (fn (b) (cut-into b (map (fn (i) (below i 2)) (range 0 (bytes-length b))))))
