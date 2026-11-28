(namespace net)
(def take-exact (fn (b n) (let ((k (bytes-length b))) (if (< n 0) (None) (if (> n k) (None) (Some (Pair (bytes-slice b 0 n) (bytes-slice b n k))))))))
