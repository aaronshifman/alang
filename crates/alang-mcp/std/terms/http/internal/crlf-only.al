(namespace http.internal)
(def crlf-only
  (fn (b)
    (let ((n (bytes-length b)))
      (all
        (fn (i)
          (let ((k (bytes-get i b)))
            (if (eq k 13)
              (if (< (+ i 1) n) (eq (bytes-get (+ i 1) b) 10) false)
              (if (eq k 10)
                (if (> i 0) (eq (bytes-get (- i 1) b) 13) false)
                true))))
        (range 0 n)))))
