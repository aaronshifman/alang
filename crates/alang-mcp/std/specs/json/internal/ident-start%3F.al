(namespace json.internal)
(spec ident-start? : (-> Char (! [] Bool))
  (prop ascii
    (fn ()
      (eq (from-chars (filter ident-start? (map int->char (range 0 128))))
        "$ABCDEFGHIJKLMNOPQRSTUVWXYZ_abcdefghijklmnopqrstuvwxyz")))
  (prop non-ascii
    (fn () (if (ident-start? #\é) false (not (ident-start? (int->char 256)))))))
