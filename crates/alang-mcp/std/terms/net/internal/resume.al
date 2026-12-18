(namespace net.internal)
(def resume
  (fn (d b)
    (let ((i (+ 1 (- (bytes-length b) (bytes-length d))))) (if (< i 0) 0 i))))
