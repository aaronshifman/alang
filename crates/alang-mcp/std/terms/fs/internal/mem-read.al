(namespace fs.internal)
(def mem-read (fn (p fs) (let ((q (path-normalize p))) (match (map-get q fs) ((Some b) (Ok b)) ((None) (if (is-dir q fs) (Err (IsDirectory)) (Err (NotFound))))))))
