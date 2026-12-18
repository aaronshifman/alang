(namespace http.internal)
(def as-token
  (fn (s)
    (let ((t (from-chars (map (fn (c) (if (tchar? c) c #\x)) (chars s)))))
      (if (eq t "") "x" t))))
