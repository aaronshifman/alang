(namespace regex.internal)
(def set-slot : (-> Int Int (List Int) (! [] (List Int)))
  (fn (k v caps)
    (match caps
      ((Nil) (Nil))
      ((Cons c r) (if (eq k 0) (Cons v r) (Cons c (set-slot (- k 1) v r)))))))
