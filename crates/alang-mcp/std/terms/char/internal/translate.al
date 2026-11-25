(namespace char.internal)
(def translate (fn (c from to) (match (find (fn (i) (eq (string-char-at from i) c)) (range 0 (string-length from))) ((Some i) (string-char-at to i)) ((None) c))))
