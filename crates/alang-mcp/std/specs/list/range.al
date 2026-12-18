(namespace list)
(spec range : (-> Int Int (! [] (List Int)))
  (prop at
    (fn (n xs ys)
      (let ((lo (low n)) (hi (+ (low n) (+ (length xs) (+ 1 (length ys))))))
        (eq (nth (length xs) (range lo hi)) (Some (+ lo (length xs)))))))
  (prop cons
    (fn (n xs)
      (let ((lo (low n)) (hi (+ (low n) (+ 1 (length xs)))))
        (eq (range lo hi) (Cons lo (range (+ lo 1) hi))))))
  (prop empty
    (fn (n xs) (let ((lo (low n))) (eq (range (+ lo (length xs)) lo) (Nil)))))
  (prop example (fn () (eq (range -1 2) (Cons -1 (Cons 0 (Cons 1 (Nil)))))))
  (prop length
    (fn (n xs)
      (let ((lo (low n)))
        (eq (length (range lo (+ lo (length xs)))) (length xs)))))
  (prop positive
    (fn (xs ys)
      (let ((lo (+ 1 (length xs))) (hi (+ (+ 1 (length xs)) (length ys))))
        (eq (range lo hi)
          (if (eq ys (Nil)) (Nil) (Cons lo (range (+ lo 1) hi)))))))
  (prop top
    (fn ()
      (eq (range 4611686018427387902 4611686018427387903)
        (Cons 4611686018427387902 (Nil))))))
