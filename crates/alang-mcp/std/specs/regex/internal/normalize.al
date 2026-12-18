(namespace regex.internal)
(spec normalize : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop canonical (fn (xs) (canonical? (normalize (gen-ranges xs)))))
  (prop examples
    (fn ()
      (eq
        (normalize (Cons (Pair 7 9) (Cons (Pair 1 2) (Cons (Pair 3 3) (Nil)))))
        (Cons (Pair 1 3) (Cons (Pair 7 9) (Nil))))))
  (prop members
    (fn (xs c)
      (let ((rs (gen-ranges xs)) (k (abs (% c 330))))
        (eq (in-class? false (normalize rs) k) (in-class? false rs k))))))
