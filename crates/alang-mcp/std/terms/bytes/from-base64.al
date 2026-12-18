(namespace bytes)
(def from-base64 : (-> String (! [exn] (Option Bytes)))
  (fn (s)
    (let ((t (string->bytes s)))
      (let ((n (bytes-length t)))
        (if (eq (% n 4) 0)
          (let ((m (- n 4)))
            (let ((pads
                    (if (eq n 0)
                      0
                      (if (eq (bytes-get (+ m 3) t) 61)
                        (if (eq (bytes-get (+ m 2) t) 61) 2 1)
                        0))))
              (let ((out
                      (bytes-concat
                        (map-strided
                          (fn (i)
                            (let ((k (if (eq i m) (- 3 pads) 3)))
                              (let ((v0 (bytes-get (bytes-get i t) b64-values))
                                    (v1
                                      (bytes-get (bytes-get (+ i 1) t)
                                        b64-values))
                                    (v2
                                      (bytes-get
                                        (if (< k 2) 65 (bytes-get (+ i 2) t))
                                        b64-values))
                                    (v3
                                      (bytes-get
                                        (if (< k 3) 65 (bytes-get (+ i 3) t))
                                        b64-values)))
                                (if (< v0 64)
                                  (if (< v1 64)
                                    (if (< v2 64)
                                      (if (< v3 64)
                                        (let ((w
                                                (+ (* 262144 v0)
                                                  (+ (* 4096 v1)
                                                    (+ (* 64 v2) v3)))))
                                          (if (eq
                                                (% w
                                                  (if (< k 2)
                                                    65536
                                                    (if (< k 3) 256 1)))
                                                0)
                                            (bytes-slice 0
                                              k
                                              (bytes-append (byte (/ w 65536))
                                                (bytes-append
                                                  (byte (% (/ w 256) 256))
                                                  (byte (% w 256)))))
                                            #x""))
                                        #x"")
                                      #x"")
                                    #x"")
                                  #x""))))
                          0
                          (/ n 4)
                          4))))
                (if (eq (bytes-length out) (- (* 3 (/ n 4)) pads))
                  (Some out)
                  (None)))))
          (None))))))
