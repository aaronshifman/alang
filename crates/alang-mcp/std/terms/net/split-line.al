(namespace net)
(def split-line (fn (b) (match (find-from b #x"0a" 0) ((None) (None)) ((Some i) (let ((e (if (> i 0) (if (eq (bytes-get b (- i 1)) 13) (- i 1) i) i))) (Some (Pair (bytes-slice b 0 e) (bytes-slice b (+ i 1) (bytes-length b)))))))))
