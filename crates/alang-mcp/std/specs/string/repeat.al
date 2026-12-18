(namespace string)
(spec repeat : (-> Int String (! [] String))
  (prop example (fn () (eq (repeat 3 "ab") "ababab")))
  (prop length
    (fn (s xs)
      (eq (string-length (repeat (length xs) s))
        (* (length xs) (string-length s)))))
  (prop non-positive (fn (s n) (eq (repeat (if (> n 0) (- 0 n) n) s) "")))
  (prop step
    (fn (s xs)
      (eq (repeat (+ 1 (length xs)) s)
        (string-append s (repeat (length xs) s))))))
