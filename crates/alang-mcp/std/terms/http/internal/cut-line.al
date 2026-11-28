(namespace http.internal)
(def cut-line (fn (b i room) (match (index-from b 10 i) ((Some j) (if (> (+ j 1) room) (Some (Err unit)) (Some (Ok (Pair (drop-cr (bytes-slice b 0 j)) (bytes-slice b (+ j 1) (bytes-length b))))))) ((None) (if (>= (bytes-length b) room) (Some (Err unit)) (None))))))
