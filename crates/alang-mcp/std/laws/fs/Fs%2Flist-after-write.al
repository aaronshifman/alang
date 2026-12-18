(namespace fs)
(effect-law Fs
  list-after-write
  (fn (s i)
    (let ((n (string-append "f" (show i))))
      (match (fs-write s (string-append "d/" n))
        ((Ok _)
          (match (fs-list "d")
            ((Ok ns) (any (fn (m) (eq m n)) ns))
            ((Err _) false)))
        ((Err _) true)))))
