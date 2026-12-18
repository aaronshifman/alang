(namespace char)
(spec is-space : (-> Char (! [] Bool))
  (prop ascii
    (fn ()
      (all
        (fn (n)
          (let ((c (int->char n)))
            (eq (is-space c)
              (if (in? c spaces) true (if (eq n 11) true (eq n 12))))))
        (codes))))
  (prop non-ascii
    (fn ()
      (if (is-space (int->char 160)) false (not (is-space (int->char 8195)))))))
