(namespace path.internal)
(def rev-parts (fn (s) (drop-empty (reverse (split s "/")))))
