(namespace string.internal)
(def no-final-crs
  (fn (x)
    (from-chars
      (fold
        (fn (acc c)
          (match acc
            ((Nil) (if (eq c #\return) acc (Cons c acc)))
            ((Cons _ _) (Cons c acc))))
        (Nil)
        (reverse (chars x))))))
