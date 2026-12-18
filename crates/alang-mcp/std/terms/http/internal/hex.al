(namespace http.internal)
(def hex
  (fn (n up)
    (let ((t (from-chars (reverse (chars (digits 16 n up))))))
      (let ((u (strip-zeros (chars t)))) (if (eq u "") "0" u)))))
