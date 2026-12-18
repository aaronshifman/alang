(namespace char)
(spec is-upper : (-> Char (! [] Bool))
  (prop alpha (fn (c) (if (is-upper c) (is-alpha c) true)))
  (prop ascii
    (fn ()
      (all (fn (n) (let ((c (int->char n))) (eq (is-upper c) (in? c uppers))))
        (codes))))
  (prop non-ascii
    (fn () (if (is-upper (int->char 192)) false (not (is-upper #\é))))))
