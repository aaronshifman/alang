(namespace bytes)
(def bytes-eq-ct : (-> Bytes Bytes (! [exn] Bool))
  (fn (a b)
    (let ((n (bytes-length a)))
      (if (eq n (bytes-length b))
        (eq
          (fold (fn (d i) (bit-or d (bit-xor (bytes-get i a) (bytes-get i b))))
            0
            (range 0 n))
          0)
        false))))
