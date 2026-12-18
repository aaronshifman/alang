(namespace char)
(spec is-alpha : (-> Char (! [] Bool))
  (prop ascii
    (fn ()
      (all
        (fn (n)
          (let ((c (int->char n)))
            (eq (is-alpha c) (if (in? c uppers) true (in? c lowers)))))
        (codes))))
  (prop cased
    (fn (c) (eq (is-alpha c) (if (is-upper c) true (is-upper (to-upper c))))))
  (prop non-ascii
    (fn () (if (is-alpha #\é) false (not (is-alpha (int->char 192)))))))
