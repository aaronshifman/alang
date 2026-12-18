(namespace http.internal)
(def ows-start
  (fn (i e b) (if (>= i e) i (if (ows-at i b) (ows-start (+ i 1) e b) i))))
