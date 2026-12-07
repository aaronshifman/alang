(namespace fs.internal)
(def under-file (fn (q fs) (any (fn (k) (is-some (below k q))) (map-keys fs))))
