(namespace bytes.internal)
(spec hex-values : Bytes
  (prop model
    (fn ()
      (let ((lower (codes "0123456789abcdef"))
            (upper (codes "0123456789ABCDEF")))
        (eq (map (fn (c) (bytes-get c hex-values)) (range 0 256))
          (map (fn (c) (position (position 16 c upper) c lower))
            (range 0 256)))))))
