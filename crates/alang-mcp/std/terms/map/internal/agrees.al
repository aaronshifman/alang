(namespace map.internal)
(def agrees (fn (m xs) (if (valid m) (eq (map-to-list m) xs) false)))
