(namespace http.internal)
(def first-named
  (fn (k ps)
    (option-map (fn (p) (match p ((Pair _ v) v)))
      (find (fn (p) (match p ((Pair n _) (eq n k)))) ps))))
