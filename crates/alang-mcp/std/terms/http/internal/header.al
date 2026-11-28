(namespace http.internal)
(def header (fn (l) (match (index-from l 58 0) ((None) (None)) ((Some i) (if (if (> i 0) (all (fn (j) (let ((k (bytes-get l j))) (if (> k 32) (< k 127) false))) (range 0 i)) false) (option-map (fn (v) (Pair (decode (bytes-slice l 0 i)) v)) (value-text (bytes-slice l (+ i 1) (bytes-length l)))) (None))))))
