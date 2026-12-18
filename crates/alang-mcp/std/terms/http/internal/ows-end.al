(namespace http.internal)
(def ows-end
  (fn (i e b) (if (<= e i) e (if (ows-at (- e 1) b) (ows-end i (- e 1) b) e))))
