(namespace net)
(def take-exact (fn (n b) (let ((k (bytes-length b))) (if (< n 0) (None) (if (> n k) (None) (Some (Pair (bytes-slice 0 n b) (bytes-slice n k b))))))))
