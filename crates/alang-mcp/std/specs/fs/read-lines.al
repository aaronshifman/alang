(namespace fs)
(spec read-lines : (-> String (! [Fs exn] (Result (List String) IoError)))
  (prop directory
    (fn ()
      (eq
        (with-memory-fs
          (fn () (let ((w (fs-write "" "d/f"))) (read-lines "d"))))
        (Err (IsDirectory)))))
  (prop missing
    (fn () (eq (with-memory-fs (fn () (read-lines "nope"))) (Err (NotFound)))))
  (prop splits
    (fn (s)
      (eq (with-memory-fs (fn () (let ((w (fs-write s "f"))) (read-lines "f"))))
        (Ok (lines s))))))
