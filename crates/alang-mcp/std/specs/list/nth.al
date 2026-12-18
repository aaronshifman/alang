(namespace list)
(spec nth : (forall (a) (-> Int (List a) (! [] (Option a))))
  (prop at
    (fn (xs x ys) (eq (nth (length xs) (append xs (Cons x ys))) (Some x))))
  (prop example (fn () (eq (nth 1 (Cons 4 (Cons 5 (Cons 6 (Nil))))) (Some 5))))
  (prop negative (fn (xs n) (eq (nth (if (< n 0) n (- -1 n)) xs) (None))))
  (prop past-end (fn (xs ys) (eq (nth (+ (length xs) (length ys)) xs) (None)))))
