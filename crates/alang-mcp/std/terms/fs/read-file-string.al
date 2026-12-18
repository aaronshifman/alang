(namespace fs)
(def read-file-string : (-> String (! [Fs] (Result String String)))
  (fn (p)
    (match (fs-read p) ((Ok s) (Ok s)) ((Err e) (Err (io-error-message p e))))))
