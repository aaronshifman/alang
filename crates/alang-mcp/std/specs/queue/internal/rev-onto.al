(namespace queue.internal)
(spec rev-onto : (forall (a) (-> (List a) (List a) (! [] (List a))))
  (prop example
    (fn ()
      (eq (rev-onto (range 0 3) (Cons 9 (Nil)))
        (Cons 2 (Cons 1 (Cons 0 (Cons 9 (Nil))))))))
  (prop model (fn (xs ys) (eq (rev-onto xs ys) (append (reverse xs) ys)))))
