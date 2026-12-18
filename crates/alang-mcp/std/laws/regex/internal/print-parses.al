(namespace regex.internal)
(law print-parses
  (fn (xs)
    (let ((p (gen-pattern 4 false xs)))
      (match (parse p)
        ((Ok (Pair ast _)) (eq (print-ast ast) p))
        ((Err _) false)))))
