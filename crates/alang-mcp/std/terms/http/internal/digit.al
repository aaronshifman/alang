(namespace http.internal)
(def digit
  (fn (base c)
    (let ((k (char->int c)))
      (let ((v
              (if (if (>= k 48) (<= k 57) false)
                (- k 48)
                (if (>= k 97) (- k 87) (if (>= k 65) (- k 55) base)))))
        (if (< v base) (Some v) (None))))))
