(namespace http.internal)
(def idle-count (fn (cl) (match cl ((HttpClient _ _ _ m) (with-mutex m (fn (xs) (Pair xs (length xs))))))))
