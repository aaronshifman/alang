(namespace fs)
(def read-lines (fn (p) (match (read-file p) ((Ok s) (Ok (lines s))) ((Err e) (Err e)))))
