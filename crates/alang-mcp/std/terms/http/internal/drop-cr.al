(namespace http.internal)
(def drop-cr (fn (b) (let ((n (bytes-length b))) (if (eq n 0) b (if (eq (bytes-get b (- n 1)) 13) (bytes-slice b 0 (- n 1)) b)))))
