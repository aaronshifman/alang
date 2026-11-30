(namespace list)
(law windows-is-model (fn (xs k) (let ((n (% k 6))) (eq (windows n xs) (if (< n 1) (Nil) (map (fn (i) (take n (drop i xs))) (range 0 (+ (- (length xs) n) 1))))))))
