(namespace bytes.internal)
(def index-from : (-> Bytes Bytes Int (! [exn div] (Option Int))) (fn (needle b i) (let ((j (+ i (bytes-length needle)))) (if (< (bytes-length b) j) (None) (if (eq (bytes-slice i j b) needle) (Some i) (index-from needle b (+ i 1)))))))
