(namespace net.internal)
(def until-cut (fn (b d m i) (let ((k (bytes-length d))) (if (< m 0) (Some (Err unit)) (match (find-from b d i) ((Some j) (if (<= j m) (Some (Ok (Pair (bytes-slice b 0 j) (bytes-slice b (+ j k) (bytes-length b))))) (Some (Err unit)))) ((None) (if (> (bytes-length b) (- (+ m k) 1)) (Some (Err unit)) (None))))))))
