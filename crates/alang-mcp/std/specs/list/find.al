(namespace list)
(spec find : (forall (a e) (-> (-> a (! e Bool)) (List a) (! e (Option a))))
  (prop cons
    (fn (x xs)
      (eq (find (fn (y) (> y 0)) (Cons x xs))
        (if (> x 0) (Some x) (find (fn (y) (> y 0)) xs)))))
  (prop first
    (fn ()
      (eq (find (fn (y) (> y 1)) (Cons 1 (Cons 3 (Cons 2 (Nil))))) (Some 3))))
  (prop nil (fn () (eq (find (fn (y) (> y 0)) (Nil)) (None))))
  (prop skips
    (fn (xs ys)
      (let ((no (filter (fn (y) (<= y 0)) xs)))
        (eq (find (fn (y) (> y 0)) (append no ys))
          (find (fn (y) (> y 0)) ys))))))
