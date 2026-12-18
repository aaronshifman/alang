(namespace http.internal)
(def sample-status
  (fn (n)
    (let ((c (+ 200 (below n 400))))
      (if (eq c 204) 200 (if (eq c 304) 200 c)))))
