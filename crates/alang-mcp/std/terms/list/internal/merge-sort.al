(namespace list.internal)
(def merge-sort
  (fn (ps)
    (match ps
      ((Nil) ps)
      ((Cons _ r)
        (match r
          ((Nil) ps)
          ((Cons _ _)
            (let ((h (half ps)))
              (merge (merge-sort (take h ps)) (merge-sort (drop h ps))))))))))
