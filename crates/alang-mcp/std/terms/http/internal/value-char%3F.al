(namespace http.internal)
(def value-char?
  (fn (c)
    (let ((k (char->int c)))
      (if (eq k 9) true (if (< k 32) false (not (eq k 127)))))))
