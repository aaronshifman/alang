(namespace char.internal)
(def in?
  (fn (c s)
    (any (fn (i) (eq (string-char-at i s) c)) (range 0 (string-length s)))))
