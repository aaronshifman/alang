(namespace fs)
(spec write-lines : (-> (List String) String (! [Fs] (Result Unit IoError)))
  (prop reads-back
    (fn (xs)
      (if (all plain-line xs)
        (eq
          (with-memory-fs
            (fn () (let ((w (write-lines xs "f"))) (read-lines "f"))))
          (Ok xs))
        true)))
  (prop text
    (fn (xs)
      (eq
        (with-memory-fs (fn () (let ((w (write-lines xs "f"))) (fs-read "f"))))
        (Ok (unlines xs))))))
