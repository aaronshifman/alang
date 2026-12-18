(namespace http.internal)
(def index-model
  (fn (b x i)
    (find (fn (j) (eq (bytes-get j b) x)) (range i (bytes-length b)))))
