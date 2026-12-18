(namespace bytes.internal)
(spec byte : (-> Int (! [exn] Bytes))
  (prop every
    (fn ()
      (eq (map (fn (v) (bytes-get 0 (byte v))) (range 0 256)) (range 0 256))))
  (prop one (fn (k) (eq (bytes-length (byte (bit-and k 255))) 1)))
  (prop value
    (fn (k) (let ((v (bit-and k 255))) (eq (bytes-get 0 (byte v)) v)))))
