(namespace array.internal)
(def copy-from : (forall (a)
                   (-> (Array a) (Array a) Int Int (! [st exn div] Unit)))
  (fn (s a i n)
    (if (>= i n)
      unit
      (let ((u (array-set! i (array-get i a) s))) (copy-from s a (+ i 1) n)))))
