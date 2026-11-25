(namespace string)
(spec repeat : (-> String Int (! [] String)) (prop example (fn () (eq (repeat "ab" 3) "ababab"))) (prop length (fn (s xs) (eq (string-length (repeat s (length xs))) (* (length xs) (string-length s))))) (prop non-positive (fn (s n) (eq (repeat s (if (> n 0) (- 0 n) n)) ""))) (prop step (fn (s xs) (eq (repeat s (+ 1 (length xs))) (string-append s (repeat s (length xs)))))))
