(namespace heap.internal)
(spec by-compare : (forall (a) (-> a (! [] (-> a (! [] Int)))))
  (prop ascending
    (fn (x y)
      (let ((c (by-compare x y)))
        (if (< x y) (< c 0) (if (> x y) (> c 0) (eq c 0)))))))
