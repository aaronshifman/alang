(namespace fs)
(effect-law Fs
  append-read
  (fn (s t p)
    (match (fs-write s p)
      ((Ok _)
        (match (fs-append t p)
          ((Ok _) (eq (fs-read p) (Ok (string-append s t))))
          ((Err _) false)))
      ((Err _) true))))
