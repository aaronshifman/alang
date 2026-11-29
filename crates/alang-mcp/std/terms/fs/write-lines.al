(namespace fs)
(def write-lines (fn (p xs) (write-file (unlines xs) p)))
