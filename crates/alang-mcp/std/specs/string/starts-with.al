(namespace string)
(spec starts-with : (-> String String (! [exn] Bool))
  (prop differs
    (fn (c d s t)
      (if (eq c d)
        true
        (not
          (starts-with (string-append (char->string d) t)
            (string-append (char->string c) s))))))
  (prop empty (fn (s) (starts-with "" s)))
  (prop examples
    (fn ()
      (if (starts-with "hé" "héllo")
        (if (starts-with "hè" "héllo") false (not (starts-with "lo" "hello")))
        false)))
  (prop longer
    (fn (s c) (not (starts-with (string-append s (char->string c)) s))))
  (prop prefix (fn (p s) (starts-with p (string-append p s)))))
