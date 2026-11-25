(namespace char.internal)
(def in? (fn (c s) (any (fn (i) (eq (string-char-at s i) c)) (range 0 (string-length s)))))
