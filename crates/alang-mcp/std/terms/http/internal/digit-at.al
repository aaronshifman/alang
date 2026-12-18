(namespace http.internal)
(def digit-at
  (fn (b i)
    (let ((k (bytes-get i b)))
      (if (if (>= k 48) (<= k 57) false) (Some (- k 48)) (None)))))
