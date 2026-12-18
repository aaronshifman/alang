(namespace list)
(spec take : (forall (a) (-> Int (List a) (! [] (List a))))
  (prop example
    (fn ()
      (eq (take 2 (Cons 1 (Cons 2 (Cons 3 (Nil))))) (Cons 1 (Cons 2 (Nil))))))
  (prop length
    (fn (xs n)
      (eq (length (take n xs))
        (if (<= n 0) 0 (if (< n (length xs)) n (length xs))))))
  (prop non-positive (fn (xs n) (eq (take (if (> n 0) (- 0 n) n) xs) (Nil))))
  (prop whole (fn (xs ys) (eq (take (+ (length xs) (length ys)) xs) xs)))
  (prop with-drop (fn (xs n) (eq (append (take n xs) (drop n xs)) xs))))
