(namespace http.internal)
(def as-value (fn (s) (from-chars (map (fn (c) (let ((k (char->int c))) (if (if (eq k 13) true (if (eq k 10) true (eq k 0))) #\x c))) (chars s)))))
