(namespace regex.internal)
(spec to-match : (-> String
                   (List (Pair String Int))
                   (List Int)
                   (! [] (Option Match)))
  (prop examples
    (fn ()
      (let ((ns (Cons (Pair "x" 1) (Nil))))
        (list.all (fn (x) x)
          (Cons
            (eq (to-match "abc" ns (Cons 1 (Cons 3 (Cons 2 (Cons 3 (Nil))))))
              (Some
                (MatchOf "abc"
                  1
                  3
                  (Cons (Some (Pair 1 3)) (Cons (Some (Pair 2 3)) (Nil)))
                  ns)))
            (Cons
              (eq (to-match "abc" ns (Cons 0 (Cons 0 (Nil))))
                (Some (MatchOf "abc" 0 0 (Cons (Some (Pair 0 0)) (Nil)) ns)))
              (Cons (eq (to-match "abc" ns (Nil)) (None)) (Nil)))))))))
