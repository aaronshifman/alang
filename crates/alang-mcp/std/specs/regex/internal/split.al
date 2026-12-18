(namespace regex.internal)
(spec split : (-> Bool Int Int (! [] Inst))
  (prop examples
    (fn ()
      (if (eq (split true 1 2) (ISplit 1 2))
        (eq (split false 1 2) (ISplit 2 1))
        false))))
