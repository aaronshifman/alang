(namespace string)
(law string-find-is-first-boundary (fn (a n b) (let ((s (string-append a (string-append n b)))) (if (eq (string-find s n) (find-model s n)) (if (eq (string-find "aéXbX" "X") (Some 3)) (if (eq (string-find "abab" "ba") (Some 1)) (eq (string-find "ab" "abc") (None)) false) false) false))))
