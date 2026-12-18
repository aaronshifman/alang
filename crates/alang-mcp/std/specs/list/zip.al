(namespace list)
(spec zip : (forall (a b) (-> (List a) (List b) (! [] (List (Pair a b)))))
  (prop example
    (fn ()
      (eq (zip (Cons 1 (Cons 2 (Nil))) (Cons 7 (Cons 8 (Cons 9 (Nil)))))
        (Cons (Pair 1 7) (Cons (Pair 2 8) (Nil))))))
  (prop length
    (fn (xs ys)
      (eq (length (zip xs ys))
        (if (< (length xs) (length ys)) (length xs) (length ys)))))
  (prop unzips
    (fn (xs ys)
      (let ((m (if (< (length xs) (length ys)) (length xs) (length ys))))
        (eq (unzip (zip xs ys)) (Pair (take m xs) (take m ys)))))))
