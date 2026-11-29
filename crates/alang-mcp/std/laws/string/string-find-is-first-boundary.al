(namespace string)
(law string-find-is-first-boundary (fn (a n b) (let ((s (string-append a (string-append n b)))) (if (eq (string-find n s) (find-model s n)) (if (eq (string-find "X" "aéXbX") (Some 3)) (if (eq (string-find "ba" "abab") (Some 1)) (eq (string-find "abc" "ab") (None)) false) false) false))))
