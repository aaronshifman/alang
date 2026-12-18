(namespace list.internal)
(def insertion-sort
  (fn (xs) (match xs ((Nil) (Nil)) ((Cons x r) (insert x (insertion-sort r))))))
