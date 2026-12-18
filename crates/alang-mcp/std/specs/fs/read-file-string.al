(namespace fs)
(spec read-file-string : (-> String (! [Fs] (Result String String)))
  (prop missing
    (fn (i)
      (let ((p (string-append "f" (show i))))
        (eq (with-memory-fs (fn () (read-file-string p)))
          (Err (io-error-message p (NotFound)))))))
  (prop reads
    (fn (s)
      (eq
        (with-memory-fs
          (fn () (let ((w (fs-write s "f"))) (read-file-string "f"))))
        (Ok s)))))
