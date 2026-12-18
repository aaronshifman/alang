(namespace map.internal)
(def ascending
  (fn (ks)
    (match ks
      ((Nil) true)
      ((Cons k r)
        (match r
          ((Nil) true)
          ((Cons j _) (if (< (compare k j) 0) (ascending r) false)))))))
