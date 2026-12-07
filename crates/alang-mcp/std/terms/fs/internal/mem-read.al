(namespace fs.internal)
(def mem-read : (forall (a) (-> String (Map String a) (! [exn] (Result a IoError)))) (fn (p fs) (let ((q (path-normalize p))) (match (map-get q fs) ((Some b) (Ok b)) ((None) (if (is-dir q fs) (Err (IsDirectory)) (Err (NotFound))))))))
