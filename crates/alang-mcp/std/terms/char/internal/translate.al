(namespace char.internal)
(def translate
  (fn (c from to)
    (match (find (fn (i) (eq (string-char-at i from) c))
             (range 0 (string-length from)))
      ((Some i) (string-char-at i to))
      ((None) c))))
