(namespace http.internal)
(def drop-cr : (-> Bytes (! [exn] Bytes))
  (fn (b)
    (let ((n (bytes-length b)))
      (if (eq n 0)
        b
        (if (eq (bytes-get (- n 1) b) 13) (bytes-slice 0 (- n 1) b) b)))))
