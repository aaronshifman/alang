(namespace fs.internal)
(def is-dir
  (fn (q fs)
    (if (eq q "/")
      true
      (if (eq q ".") true (any (fn (k) (is-some (below q k))) (map-keys fs))))))
