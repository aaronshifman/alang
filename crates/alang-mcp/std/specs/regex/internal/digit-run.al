(namespace regex.internal)
(spec digit-run : (-> (List Int) (List Int) (! [] (Pair (List Int) (List Int))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (digit-run (Cons 49 (Cons 50 (Cons 97 (Nil)))) (Nil))
            (Pair (Cons 49 (Cons 50 (Nil))) (Cons 97 (Nil))))
          (Cons
            (eq (digit-run (Cons 48 (Cons 57 (Nil))) (Nil))
              (Pair (Cons 48 (Cons 57 (Nil))) (Nil)))
            (Cons
              (eq (digit-run (Cons 97 (Nil)) (Nil))
                (Pair (Nil) (Cons 97 (Nil))))
              (Nil))))))))
