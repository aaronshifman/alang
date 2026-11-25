(namespace list)
(def range (fn (lo hi) (if (>= lo hi) (Nil) (Cons lo (range (+ lo 1) hi)))))
