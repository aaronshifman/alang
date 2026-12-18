(namespace http.internal)
(def as-value
  (fn (s) (from-chars (map (fn (c) (if (value-char? c) c #\x)) (chars s)))))
