(namespace fs)
(def write-lines : (-> (List String) String (! [Fs] (Result Unit IoError)))
  (fn (xs p) (fs-write (unlines xs) p)))
