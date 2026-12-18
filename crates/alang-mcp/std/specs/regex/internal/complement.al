(namespace regex.internal)
(spec complement : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop canonical
    (fn (xs) (canonical? (complement (normalize (gen-ranges xs))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons (eq (complement (Nil)) (Cons (Pair 0 1114111) (Nil)))
          (Cons (eq (complement (Cons (Pair 0 1114111) (Nil))) (Nil))
            (Cons
              (eq (complement (Cons (Pair 0 5) (Nil)))
                (Cons (Pair 6 1114111) (Nil)))
              (Cons
                (eq (complement (Cons (Pair 5 1114111) (Nil)))
                  (Cons (Pair 0 4) (Nil)))
                (Cons
                  (eq (complement (Cons (Pair 3 3) (Cons (Pair 5 6) (Nil))))
                    (Cons (Pair 0 2)
                      (Cons (Pair 4 4) (Cons (Pair 7 1114111) (Nil)))))
                  (Cons
                    (eq (complement (Cons (Pair 0 1114110) (Nil)))
                      (Cons (Pair 1114111 1114111) (Nil)))
                    (Nil))))))))))
  (prop members
    (fn (xs c)
      (let ((rs (normalize (gen-ranges xs))) (k (abs (% c 330))))
        (eq (in-class? false (complement rs) k)
          (not (in-class? false rs k)))))))
