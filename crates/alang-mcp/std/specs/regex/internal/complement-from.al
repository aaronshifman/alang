(namespace regex.internal)
(spec complement-from : (-> Int
                          (List (Pair Int Int))
                          (! [] (List (Pair Int Int))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (eq (complement-from 10 (Nil)) (Cons (Pair 10 1114111) (Nil)))
          (Cons
            (eq (complement-from 10 (Cons (Pair 10 20) (Nil)))
              (Cons (Pair 21 1114111) (Nil)))
            (Cons
              (eq (complement-from 10 (Cons (Pair 12 20) (Nil)))
                (Cons (Pair 10 11) (Cons (Pair 21 1114111) (Nil))))
              (Cons
                (eq (complement-from 1114111 (Nil))
                  (Cons (Pair 1114111 1114111) (Nil)))
                (Cons (eq (complement-from 1114112 (Nil)) (Nil)) (Nil))))))))))
