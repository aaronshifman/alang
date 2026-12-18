(namespace fs)
(effect-law Fs
  write-read
  (fn (s p)
    (match (fs-write s p) ((Ok _) (eq (fs-read p) (Ok s))) ((Err _) true))))
