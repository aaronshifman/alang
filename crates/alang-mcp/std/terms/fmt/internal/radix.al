(namespace fmt.internal)
(def radix : (-> Int Int Int (! [exn] String))
  (fn (bits count u)
    (let ((mask (- (shift-left bits 1) 1)))
      (from-chars
        (map (fn (d) (string-char-at d hex-chars))
          (drop-zeros
            (map (fn (i) (bit-and (shift-right-logical (* bits i) u) mask))
              (reverse (range 0 count)))))))))
