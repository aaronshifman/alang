(namespace net.internal)
(def find-from
  (fn (b d i)
    (let ((j (+ i (bytes-length d))))
      (if (> j (bytes-length b))
        (None)
        (if (eq (bytes-slice i j b) d) (Some i) (find-from b d (+ i 1)))))))
