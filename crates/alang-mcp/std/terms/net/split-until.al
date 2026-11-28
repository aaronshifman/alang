(namespace net)
(def split-until (fn (b d) (let ((k (bytes-length d))) (if (eq k 0) (None) (match (find-from b d 0) ((None) (None)) ((Some i) (Some (Pair (bytes-slice b 0 i) (bytes-slice b (+ i k) (bytes-length b))))))))))
