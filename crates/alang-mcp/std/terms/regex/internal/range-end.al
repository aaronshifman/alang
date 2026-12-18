(namespace regex.internal)
(def range-end : (-> (List (Pair Int Int))
                   (! [] (Option (Pair Int (Pair Int (List (Pair Int Int)))))))
  (fn (cs)
    (match cs
      ((Cons (Pair _ c) r)
        (if (eq c 45)
          (match r
            ((Cons (Pair at d) r2)
              (if (eq d 93) (None) (Some (Pair at (Pair d r2)))))
            ((Nil) (None)))
          (None)))
      ((Nil) (None)))))
