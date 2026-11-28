(namespace http.internal)
(def index-from (fn (b x i) (if (>= i (bytes-length b)) (None) (if (eq (bytes-get b i) x) (Some i) (index-from b x (+ i 1))))))
