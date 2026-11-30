(namespace bytes)
(def bytes-index-of : (-> Bytes Bytes (! [exn] (Option Int))) (fn (needle b) (let ((n (bytes-length needle))) (find (fn (i) (eq (bytes-slice i (+ i n) b) needle)) (range 0 (+ (- (bytes-length b) n) 1))))))
