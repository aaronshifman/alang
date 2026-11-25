(namespace fs)
(def write-lines (fn (p xs) (write-file p (unlines xs))))
