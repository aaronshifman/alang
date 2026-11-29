(namespace fs)
(def write-lines (fn (xs p) (write-file (unlines xs) p)))
