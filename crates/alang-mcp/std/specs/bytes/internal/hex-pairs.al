(namespace bytes.internal)
(spec hex-pairs : String
  (prop model
    (fn ()
      (let ((d "0123456789abcdef"))
        (eq hex-pairs
          (join ""
            (map
              (fn (v)
                (let ((hi (/ v 16)) (lo (% v 16)))
                  (string-append (substring hi (+ hi 1) d)
                    (substring lo (+ lo 1) d))))
              (range 0 256))))))))
