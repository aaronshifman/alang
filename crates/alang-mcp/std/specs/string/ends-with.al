(namespace string)
(spec ends-with : (-> String String (! [exn] Bool))
  (prop differs
    (fn (c d s t)
      (if (eq c d)
        true
        (not
          (ends-with (string-append t (char->string d))
            (string-append s (char->string c)))))))
  (prop empty (fn (s) (ends-with "" s)))
  (prop examples
    (fn ()
      (if (ends-with "lo" "héllo")
        (if (ends-with "hé" "héllo") false (not (ends-with "e" "hé")))
        false)))
  (prop longer
    (fn (s c) (not (ends-with (string-append (char->string c) s) s))))
  (prop suffix (fn (s p) (ends-with p (string-append s p)))))
