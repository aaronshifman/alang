(namespace bytes)
(def to-base64 : (-> Bytes (! [exn] String))
  (fn (b)
    (let ((n (bytes-length b)))
      (join ""
        (map-strided
          (fn (i)
            (let ((x0 (bytes-get i b)) (rest (- n i)))
              (let ((c0 (b64char (/ x0 4))) (h1 (* 16 (% x0 4))))
                (if (< rest 2)
                  (string-append c0 (string-append (b64char h1) "=="))
                  (let ((x1 (bytes-get (+ i 1) b)))
                    (let ((c1 (b64char (+ h1 (/ x1 16)))) (h2 (* 4 (% x1 16))))
                      (if (< rest 3)
                        (string-append c0
                          (string-append c1 (string-append (b64char h2) "=")))
                        (let ((x2 (bytes-get (+ i 2) b)))
                          (string-append c0
                            (string-append c1
                              (string-append (b64char (+ h2 (/ x2 64)))
                                (b64char (% x2 64)))))))))))))
          0
          (/ (+ n 2) 3)
          3)))))
