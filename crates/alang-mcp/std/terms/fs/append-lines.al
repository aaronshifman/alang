(namespace fs)
(def append-lines (fn (p xs) (append-file p (unlines xs))))
