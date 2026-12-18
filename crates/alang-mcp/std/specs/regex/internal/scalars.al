(namespace regex.internal)
(spec scalars : (-> String (! [exn] (List (Pair Int Int))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (scalars "a€😀")
            (Cons (Pair 0 97)
              (Cons (Pair 1 8364) (Cons (Pair 4 128512) (Nil)))))
          (Cons (eq (scalars "") (Nil)) (Nil))))))
  (prop values
    (fn (s)
      (eq (map (fn (p) (match p ((Pair _ c) (int->char c)))) (scalars s))
        (chars s)))))
