(namespace fs)
(def append-lines : (-> (List String) String (! [Fs] (Result Unit IoError)))
  (fn (xs p) (fs-append (unlines xs) p)))
