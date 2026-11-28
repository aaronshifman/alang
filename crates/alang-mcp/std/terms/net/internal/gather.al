(namespace net.internal)
(def gather (fn (c need acc) (if (<= need 0) (Pair (Ok true) acc) (match (tcp-read c 65536) ((Err e) (Pair (Err e) acc)) ((Ok more) (let ((k (bytes-length more))) (if (eq k 0) (Pair (Ok false) acc) (gather c (- need k) (Cons more acc)))))))))
