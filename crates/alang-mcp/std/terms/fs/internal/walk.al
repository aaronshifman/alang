(namespace fs.internal)
(def walk (fn (dir acc) (match (list-dir dir) ((Err e) (Err (Pair dir e))) ((Ok names) (entries (under dir) (array-to-list names) acc)))))
