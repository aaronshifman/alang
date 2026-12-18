(namespace char)
(spec to-upper : (-> Char (! [exn] Char))
  (prop after-lower (fn (c) (eq (to-upper (to-lower c)) (to-upper c))))
  (prop ascii
    (fn ()
      (all
        (fn (n)
          (let ((c (int->char n)))
            (eq (to-upper c) (translate c lowers uppers))))
        (codes))))
  (prop idempotent (fn (c) (eq (to-upper (to-upper c)) (to-upper c))))
  (prop non-ascii
    (fn ()
      (if (eq (to-upper #\é) #\é)
        (eq (to-upper (int->char 192)) (int->char 192))
        false)))
  (prop non-ascii-fixed
    (fn (c) (if (>= (char->int c) 128) (eq (to-upper c) c) true))))
