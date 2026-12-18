(namespace net.internal)
(def room
  (fn (m extra b)
    (if (>= m 65536)
      65536
      (max 1 (min (- (+ m extra) (bytes-length b)) 65536)))))
