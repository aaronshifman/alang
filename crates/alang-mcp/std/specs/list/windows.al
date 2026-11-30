(namespace list)
(spec windows : (forall (a) (-> Int (List a) (! [] (List (List a))))) (prop example (fn () (eq (windows 2 (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Cons (Cons 1 (Cons 2 (Nil))) (Cons (Cons 2 (Cons 3 (Nil))) (Nil)))))) (prop model (fn (xs k) (let ((n (% k 6))) (eq (windows n xs) (if (< n 1) (Nil) (map (fn (i) (take n (drop i xs))) (range 0 (+ (- (length xs) n) 1)))))))))
