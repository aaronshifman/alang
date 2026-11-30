(namespace net)
(def split-line : (-> Bytes (! [exn] (Option (Pair Bytes Bytes)))) (fn (b) (match (find-from b #x"0a" 0) ((None) (None)) ((Some i) (let ((e (if (> i 0) (if (eq (bytes-get (- i 1) b) 13) (- i 1) i) i))) (Some (Pair (bytes-slice 0 e b) (bytes-slice (+ i 1) (bytes-length b) b))))))))
