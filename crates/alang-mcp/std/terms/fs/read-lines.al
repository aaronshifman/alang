(namespace fs)
(def read-lines : (-> String (! [Fs exn] (Result (List String) IoError)))
  (fn (p) (match (fs-read p) ((Ok s) (Ok (lines s))) ((Err e) (Err e)))))
