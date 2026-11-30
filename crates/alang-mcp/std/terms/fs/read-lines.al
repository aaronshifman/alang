(namespace fs)
(def read-lines : (-> String (! [io exn] (Result (List String) IoError))) (fn (p) (match (read-file p) ((Ok s) (Ok (lines s))) ((Err e) (Err e)))))
