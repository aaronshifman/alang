(namespace http.internal)
(def index-from
  (fn (b x i)
    (if (>= i (bytes-length b))
      (None)
      (if (eq (bytes-get i b) x) (Some i) (index-from b x (+ i 1))))))
