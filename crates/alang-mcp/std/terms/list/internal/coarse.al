(namespace list.internal)
(def coarse (fn (p) (match p ((Pair k x) (Pair (if (< k 0) 0 1) x)))))
