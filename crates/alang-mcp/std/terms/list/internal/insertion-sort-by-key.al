(namespace list.internal)
(def insertion-sort-by-key
  (fn (ps)
    (match ps
      ((Nil) (Nil))
      ((Cons p r) (insert-by-key p (insertion-sort-by-key r))))))
