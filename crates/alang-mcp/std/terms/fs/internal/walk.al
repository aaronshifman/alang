(namespace fs.internal)
(def walk
  (fn (dir acc)
    (match (fs-list dir)
      ((Err e) (Err (Pair dir e)))
      ((Ok names) (entries (under dir) names acc)))))
