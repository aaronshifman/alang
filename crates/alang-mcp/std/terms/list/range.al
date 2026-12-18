(namespace list)
(def range : (-> Int Int (! [div] (List Int)))
  (fn (lo hi) (if (>= lo hi) (Nil) (Cons lo (range (+ lo 1) hi)))))
