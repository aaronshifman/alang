(namespace fs)
(def write-lines : (-> (List String) String (! [io exn] (Result Unit IoError))) (fn (xs p) (write-file (unlines xs) p)))
