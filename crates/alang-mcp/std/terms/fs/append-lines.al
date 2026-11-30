(namespace fs)
(def append-lines : (-> (List String) String (! [io exn] (Result Unit IoError))) (fn (xs p) (append-file (unlines xs) p)))
