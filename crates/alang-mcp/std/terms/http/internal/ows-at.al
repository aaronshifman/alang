(namespace http.internal)
(def ows-at (fn (j b) (let ((k (bytes-get j b))) (if (eq k 32) true (eq k 9)))))
