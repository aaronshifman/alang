(namespace int)
(def pow : (-> Int Int (! [] (Option Int)))
  (fn (b n)
    (if (< n 0) (None) (match (pow-up n 1 b) ((Pair _ acc) (Some acc))))))
