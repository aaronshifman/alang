(namespace list)
(spec drop : (forall (a) (-> Int (List a) (! [] (List a))))
  (prop example
    (fn () (eq (drop 2 (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Cons 3 (Nil)))))
  (prop length
    (fn (xs n)
      (eq (length (drop n xs))
        (- (length xs) (if (<= n 0) 0 (if (< n (length xs)) n (length xs)))))))
  (prop non-positive (fn (xs n) (eq (drop (if (> n 0) (- 0 n) n) xs) xs)))
  (prop past-end (fn (xs ys) (eq (drop (+ (length xs) (length ys)) xs) (Nil))))
  (prop with-take (fn (xs n) (eq (append (take n xs) (drop n xs)) xs))))
