(namespace fs)
(def walk-dir (fn (dir) (match (walk dir (Nil)) ((Err e) (Err e)) ((Ok ps) (Ok (sort ps))))))
