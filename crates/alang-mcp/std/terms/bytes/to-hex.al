(namespace bytes)
(def to-hex : (-> Bytes (! [exn] String))
  (fn (b)
    (join ""
      (map-strided
        (fn (i)
          (let ((v (* 2 (bytes-get i b)))) (substring v (+ v 2) hex-pairs)))
        0
        (bytes-length b)
        1))))
