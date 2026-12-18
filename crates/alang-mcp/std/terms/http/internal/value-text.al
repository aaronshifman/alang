(namespace http.internal)
(def value-text
  (fn (b)
    (if (any
          (fn (j)
            (let ((k (bytes-get j b)))
              (if (eq k 13) true (if (eq k 10) true (eq k 0)))))
          (range 0 (bytes-length b)))
      (None)
      (Some (decode (trim-bytes 0 (bytes-length b) b))))))
