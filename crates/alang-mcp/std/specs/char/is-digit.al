(namespace char)
(spec is-digit : (-> Char (! [] Bool))
  (prop ascii
    (fn ()
      (all (fn (n) (let ((c (int->char n))) (eq (is-digit c) (in? c digits))))
        (codes))))
  (prop non-ascii (fn () (not (is-digit #\é))))
  (prop not-alpha (fn (c) (if (is-digit c) (not (is-alpha c)) true))))
