(namespace regex.internal)
(spec merge-ranges : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (prop canonical (fn (xs) (canonical? (merge-ranges (sort (gen-ranges xs))))))
  (prop examples
    (fn ()
      (list.all (fn (b) b)
        (Cons
          (eq (merge-ranges (Cons (Pair 1 2) (Cons (Pair 3 4) (Nil))))
            (Cons (Pair 1 4) (Nil)))
          (Cons
            (eq (merge-ranges (Cons (Pair 1 10) (Cons (Pair 2 3) (Nil))))
              (Cons (Pair 1 10) (Nil)))
            (Cons
              (eq (merge-ranges (Cons (Pair 1 5) (Cons (Pair 5 8) (Nil))))
                (Cons (Pair 1 8) (Nil)))
              (Cons
                (eq
                  (merge-ranges
                    (Cons (Pair 1 2) (Cons (Pair 4 5) (Cons (Pair 7 7) (Nil)))))
                  (Cons (Pair 1 2) (Cons (Pair 4 5) (Cons (Pair 7 7) (Nil)))))
                (Cons (eq (merge-ranges (Nil)) (Nil)) (Nil)))))))))
  (prop members
    (fn (xs c)
      (let ((rs (sort (gen-ranges xs))) (k (abs (% c 330))))
        (eq (in-class? false (merge-ranges rs) k) (in-class? false rs k))))))
