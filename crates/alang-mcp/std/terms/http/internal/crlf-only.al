(namespace http.internal)
(def crlf-only (fn (b) (let ((n (bytes-length b))) (all (fn (i) (let ((k (bytes-get b i))) (if (eq k 13) (if (< (+ i 1) n) (eq (bytes-get b (+ i 1)) 10) false) (if (eq k 10) (if (> i 0) (eq (bytes-get b (- i 1)) 13) false) true)))) (range 0 n)))))
