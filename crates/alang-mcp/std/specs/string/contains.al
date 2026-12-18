(namespace string)
(spec contains : (-> String String (! [exn] Bool))
  (prop examples
    (fn ()
      (if (contains "ll" "héllo")
        (if (contains "" "abc") (not (contains "abd" "abc")) false)
        false)))
  (prop inside (fn (a n b) (contains n (string-append a (string-append n b)))))
  (prop longer
    (fn (s c) (not (contains (string-append s (char->string c)) s)))))
