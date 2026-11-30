(namespace fs)
(def read-file-string : (-> String (! [io exn] (Result String String))) (fn (p) (match (read-file p) ((Ok s) (Ok s)) ((Err e) (Err (io-error-message p e))))))
