(namespace fs.internal)
(def mem-write : (forall (a)
                   (-> a
                     String
                     (Map String a)
                     (! [exn] (Pair (Result Unit IoError) (Map String a)))))
  (fn (b p fs)
    (let ((q (path-normalize p)))
      (if (is-dir q fs)
        (Pair (Err (IsDirectory)) fs)
        (if (under-file q fs)
          (Pair (Err (Other "not a directory")) fs)
          (Pair (Ok unit) (map-put q b fs)))))))
