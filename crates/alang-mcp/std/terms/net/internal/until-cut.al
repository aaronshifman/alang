(namespace net.internal)
(def until-cut
  (fn (b d m i)
    (let ((k (bytes-length d)))
      (if (< m 0)
        (Some (Err unit))
        (match (find-from b d i)
          ((Some j)
            (if (<= j m)
              (Some
                (Ok
                  (Pair (bytes-slice 0 j b)
                    (bytes-slice (+ j k) (bytes-length b) b))))
              (Some (Err unit))))
          ((None)
            (if (>= (- (bytes-length b) k) m) (Some (Err unit)) (None))))))))
