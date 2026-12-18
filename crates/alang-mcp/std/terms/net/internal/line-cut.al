(namespace net.internal)
(def line-cut
  (fn (b m i)
    (if (< m 0)
      (Some (Err unit))
      (match (find-from b #x"0a" i)
        ((Some j)
          (let ((e
                  (if (if (> j 0) (eq (bytes-get (- j 1) b) 13) false)
                    (- j 1)
                    j)))
            (if (<= e m)
              (Some
                (Ok
                  (Pair (bytes-slice 0 e b)
                    (bytes-slice (+ j 1) (bytes-length b) b))))
              (Some (Err unit)))))
        ((None) (if (> (- (bytes-length b) 1) m) (Some (Err unit)) (None)))))))
