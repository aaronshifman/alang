(namespace fs)
(def append-lines (fn (xs p) (append-file (unlines xs) p)))
