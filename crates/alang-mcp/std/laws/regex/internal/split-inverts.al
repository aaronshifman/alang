(namespace regex.internal)
(law split-inverts
  (fn (xs ys)
    (let ((p (gen-pattern 3 false xs)) (s (gen-input ys)))
      (match (regex-compile p)
        ((Ok re)
          (eq
            (interleave (regex-split re s)
              (map match-text (regex-find-all re s)))
            s))
        ((Err _) false)))))
