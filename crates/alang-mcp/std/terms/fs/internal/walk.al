(namespace fs.internal)
(def walk (fn (dir acc) (match (list-dir dir) ((Err e) (Err e)) ((Ok names) (entries (under dir) (array-to-list names) acc)))))
