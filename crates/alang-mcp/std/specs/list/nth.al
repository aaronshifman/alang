(namespace list)
(spec nth : (forall (a) (-> (List a) Int (! [] (Option a)))) (prop at (fn (xs x ys) (eq (nth (append xs (Cons x ys)) (length xs)) (Some x)))) (prop example (fn () (eq (nth (Cons 4 (Cons 5 (Cons 6 (Nil)))) 1) (Some 5)))) (prop negative (fn (xs n) (eq (nth xs (if (< n 0) n (- -1 n))) (None)))) (prop past-end (fn (xs ys) (eq (nth xs (+ (length xs) (length ys))) (None)))))
