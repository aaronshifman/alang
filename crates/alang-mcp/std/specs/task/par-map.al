(namespace task)
(spec par-map : (forall (a b e)
                  (-> Int (-> a (! e b)) (List a) (! [exn async | e] (List b))))
  (prop eight
    (fn (xs) (eq (par-map 8 (fn (x) (+ x 1)) xs) (map (fn (x) (+ x 1)) xs))))
  (prop example
    (fn ()
      (eq (par-map 3 (fn (x) (* x x)) (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Nil))))))
        (Cons 1 (Cons 4 (Cons 9 (Cons 16 (Nil))))))))
  (prop non-positive
    (fn (n xs)
      (let ((m (- 0 (abs n))))
        (eq (par-map m (fn (x) (* x 3)) xs) (map (fn (x) (* x 3)) xs)))))
  (prop one
    (fn (xs) (eq (par-map 1 (fn (x) (+ x 1)) xs) (map (fn (x) (+ x 1)) xs))))
  (prop two
    (fn (xs) (eq (par-map 2 (fn (x) (+ x 1)) xs) (map (fn (x) (+ x 1)) xs)))))
