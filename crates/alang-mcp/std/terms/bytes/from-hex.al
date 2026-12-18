(namespace bytes)
(def from-hex : (-> String (! [exn] (Option Bytes)))
  (fn (s)
    (let ((t (string->bytes s)))
      (let ((n (bytes-length t)))
        (let ((out
                (bytes-concat
                  (map-strided
                    (fn (i)
                      (let ((hi (bytes-get (bytes-get i t) hex-values))
                            (lo (bytes-get (bytes-get (+ i 1) t) hex-values)))
                        (if (< hi 16)
                          (if (< lo 16) (byte (+ (* 16 hi) lo)) #x"")
                          #x"")))
                    0
                    (/ n 2)
                    2))))
          (if (eq (* 2 (bytes-length out)) n) (Some out) (None)))))))
