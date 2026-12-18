(namespace list)
(law sort-by-is-stable
  (fn (ps)
    (eq (sort-by (fn (p) (match p ((Pair k _) k))) ps)
      (insertion-sort-by-key ps))))
