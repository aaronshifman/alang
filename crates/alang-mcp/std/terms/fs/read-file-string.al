(namespace fs)
(def read-file-string (fn (p) (match (read-file p) ((Ok s) (Ok s)) ((Err e) (Err (io-error-message p e))))))
