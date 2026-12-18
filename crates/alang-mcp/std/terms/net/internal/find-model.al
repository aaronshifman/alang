(namespace net.internal)
(def find-model
  (fn (b d i)
    (let ((k (bytes-length d)))
      (find (fn (j) (eq (bytes-slice j (+ j k) b) d))
        (range i (+ 1 (- (bytes-length b) k)))))))
