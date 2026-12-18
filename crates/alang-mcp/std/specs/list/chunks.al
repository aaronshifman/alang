(namespace list)
(spec chunks : (forall (a) (-> Int (List a) (! [] (List (List a)))))
  (prop concat (fn (xs k) (eq (concat (chunks (% k 5) xs)) xs)))
  (prop example
    (fn ()
      (eq (chunks 2 (Cons 1 (Cons 2 (Cons 3 (Nil)))))
        (Cons (Cons 1 (Cons 2 (Nil))) (Cons (Cons 3 (Nil)) (Nil))))))
  (prop nonpositive
    (fn (xs n) (if (< n 1) (eq (chunks n xs) (chunks 1 xs)) true)))
  (prop sizes
    (fn (xs k)
      (let ((n (% k 5))) (chunk-sizes-ok (if (< n 1) 1 n) (chunks n xs))))))
