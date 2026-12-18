(namespace list)
(law sort-by-ties
  (fn (ps)
    (let ((ps (map coarse ps)))
      (eq (sort-by (fn (p) (match p ((Pair k _) k))) ps)
        (insertion-sort-by-key ps)))))
