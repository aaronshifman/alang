(namespace net.internal)
(def gather (fn (s need acc) (if (<= need 0) (Pair (Ok true) acc) (match (stream-read 65536 s) ((Err e) (Pair (Err e) acc)) ((Ok more) (let ((k (bytes-length more))) (if (eq k 0) (Pair (Ok false) acc) (gather s (- need k) (Cons more acc)))))))))
