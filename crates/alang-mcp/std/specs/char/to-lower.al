(namespace char)
(spec to-lower : (-> Char (! [exn] Char))
  (prop after-upper (fn (c) (eq (to-lower (to-upper c)) (to-lower c))))
  (prop ascii
    (fn ()
      (all
        (fn (n)
          (let ((c (int->char n)))
            (eq (to-lower c) (translate c uppers lowers))))
        (codes))))
  (prop idempotent (fn (c) (eq (to-lower (to-lower c)) (to-lower c))))
  (prop non-ascii
    (fn ()
      (if (eq (to-lower #\é) #\é)
        (eq (to-lower (int->char 192)) (int->char 192))
        false)))
  (prop non-ascii-fixed
    (fn (c) (if (>= (char->int c) 128) (eq (to-lower c) c) true))))
