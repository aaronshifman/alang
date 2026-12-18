(namespace json.internal)
(spec hexval : (-> Int (! [] Int))
  (prop hex-digits
    (fn ()
      (eq (filter (fn (c) (>= (hexval c) 0)) (range -1 256))
        (append (range 48 58) (append (range 65 71) (range 97 103))))))
  (prop others
    (fn ()
      (let ((hex (append (range 48 58) (append (range 65 71) (range 97 103)))))
        (all (fn (c) (if (any (fn (h) (eq h c)) hex) true (eq (hexval c) -1)))
          (range -1 256)))))
  (prop values
    (fn ()
      (eq
        (map hexval
          (append (range 48 58) (append (range 65 71) (range 97 103))))
        (append (range 0 16) (range 10 16))))))
