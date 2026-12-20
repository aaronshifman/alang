(namespace array.internal)
(def fill-from : (forall (a) (-> a (Array a) Int Int (! [st exn div] Unit)))
  (fn (x a i n)
    (if (>= i n)
      unit
      (let ((u (array-set! i x a))) (fill-from x a (+ i 1) n)))))
