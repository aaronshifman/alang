(namespace bytes)
(def bytes-split-at : (-> Int Bytes (! [exn] (Pair Bytes Bytes))) (fn (i b) (let ((n (bytes-length b))) (let ((j (clamp 0 n i))) (Pair (bytes-slice 0 j b) (bytes-slice j n b))))))
