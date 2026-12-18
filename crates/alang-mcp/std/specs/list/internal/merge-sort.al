(namespace list.internal)
(spec merge-sort : (forall (k a)
                     (-> (List (Pair k a)) (! [] (List (Pair k a)))))
  (prop is-insertion-sort
    (fn (ps) (eq (merge-sort ps) (insertion-sort-by-key ps))))
  (prop stable
    (fn (ps)
      (let ((ps (map coarse ps)))
        (eq (merge-sort ps) (insertion-sort-by-key ps))))))
