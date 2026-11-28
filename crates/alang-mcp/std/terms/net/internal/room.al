(namespace net.internal)
(def room (fn (cap b) (let ((n (- cap (bytes-length b)))) (if (< n 1) 1 (if (> n 65536) 65536 n)))))
