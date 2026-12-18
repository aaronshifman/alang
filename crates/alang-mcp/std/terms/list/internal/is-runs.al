(namespace list.internal)
(def is-runs
  (fn (key xs gs)
    (if (eq (concat (map (fn (g) (match g ((Pair _ ys) ys))) gs)) xs)
      (if (all
            (fn (g)
              (match g
                ((Pair k ys)
                  (match ys
                    ((Nil) false)
                    ((Cons _ _) (all (fn (y) (eq (key y) k)) ys))))))
            gs)
        (no-adjacent-equal (map (fn (g) (match g ((Pair k _) k))) gs))
        false)
      false)))
