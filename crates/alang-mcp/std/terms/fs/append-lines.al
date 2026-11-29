(namespace fs)
(def append-lines (fn (p xs) (append-file (unlines xs) p)))
