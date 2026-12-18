(namespace regex.internal)
(def fold-case : (-> (List (Pair Int Int)) (! [] (List (Pair Int Int))))
  (fn (rs)
    (normalize
      (fold (fn (acc c) (Cons (Pair c c) acc))
        rs
        (filter (fn (c) (in-class? false rs (other-case c))) letters)))))
