(namespace bytes.internal)
(spec b64-values : Bytes
  (prop model
    (fn ()
      (let ((xs (codes alphabet)))
        (eq (map (fn (c) (bytes-get c b64-values)) (range 0 256))
          (map (fn (c) (position 64 c xs)) (range 0 256)))))))
