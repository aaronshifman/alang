(namespace array.internal)
(def of
  (fn (x xs)
    (let ((a (array-new 1 x)))
      (let ((u (fold (fn (v y) (array-push! y a)) unit xs))) a))))
