(namespace regex.internal)
(spec fold-case : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop canonical
    (fn (xs) (canonical? (fold-case (normalize (gen-ranges xs))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (fold-case (Cons (Pair 107 107) (Nil)))
            (Cons (Pair 75 75) (Cons (Pair 107 107) (Nil))))
          (Cons
            (eq (fold-case (Cons (Pair 75 75) (Nil)))
              (Cons (Pair 75 75) (Cons (Pair 107 107) (Nil))))
            (Cons
              (eq (fold-case (Cons (Pair 65 65) (Nil)))
                (Cons (Pair 65 65) (Cons (Pair 97 97) (Nil))))
              (Cons
                (eq (fold-case (Cons (Pair 122 122) (Nil)))
                  (Cons (Pair 90 90) (Cons (Pair 122 122) (Nil))))
                (Cons
                  (eq (fold-case (Cons (Pair 0 1114111) (Nil)))
                    (Cons (Pair 0 1114111) (Nil)))
                  (Cons
                    (eq
                      (fold-case
                        (Cons (Pair 48 64)
                          (Cons (Pair 91 96) (Cons (Pair 123 127) (Nil)))))
                      (Cons (Pair 48 64)
                        (Cons (Pair 91 96) (Cons (Pair 123 127) (Nil)))))
                    (Cons
                      (eq (fold-case (Cons (Pair 88 99) (Nil)))
                        (Cons (Pair 65 67)
                          (Cons (Pair 88 99) (Cons (Pair 120 122) (Nil)))))
                      (Cons (eq (fold-case (Nil)) (Nil)) (Nil))))))))))))
  (prop members
    (fn (xs c)
      (let ((rs (normalize (gen-ranges xs))) (k (+ 60 (abs (% c 70)))))
        (eq (in-class? false (fold-case rs) k)
          (if (in-class? false rs k)
            true
            (in-class? false rs (other-case k))))))))
