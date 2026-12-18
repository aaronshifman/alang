(namespace list.internal)
(def chunks-go : (forall (a)
                   (-> Int
                     Int
                     (List a)
                     (List (List a))
                     (List a)
                     (! [] (List (List a)))))
  (fn (w k cur done xs)
    (match xs
      ((Nil)
        (reverse
          (match cur ((Nil) done) ((Cons _ _) (Cons (reverse cur) done)))))
      ((Cons x r)
        (if (eq (+ k 1) w)
          (chunks-go w 0 (Nil) (Cons (reverse (Cons x cur)) done) r)
          (chunks-go w (+ k 1) (Cons x cur) done r))))))
