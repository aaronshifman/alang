(namespace fs.internal)
(def mem-info
  (fn (p fs)
    (let ((q (path-normalize p)))
      (match (map-get q fs)
        ((Some b) (Ok (FileInfo (bytes-length b) false 0)))
        ((None)
          (if (is-dir q fs) (Ok (FileInfo 0 true 0)) (Err (NotFound))))))))
