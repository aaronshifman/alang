(namespace fs.internal)
(def mem-list
  (fn (p fs)
    (let ((q (path-normalize p)))
      (if (map-has q fs)
        (Err (Other "not a directory"))
        (if (is-dir q fs) (Ok (children q fs)) (Err (NotFound)))))))
