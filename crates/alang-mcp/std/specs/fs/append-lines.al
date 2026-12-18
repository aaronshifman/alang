(namespace fs)
(spec append-lines : (-> (List String) String (! [Fs] (Result Unit IoError)))
  (prop appends
    (fn (xs ys)
      (if (all plain-line (append xs ys))
        (eq
          (with-memory-fs
            (fn ()
              (let ((w (write-lines xs "f")) (a (append-lines ys "f")))
                (read-lines "f"))))
          (Ok (append xs ys)))
        true)))
  (prop creates
    (fn (xs)
      (eq
        (with-memory-fs (fn () (let ((w (append-lines xs "f"))) (fs-read "f"))))
        (Ok (unlines xs))))))
