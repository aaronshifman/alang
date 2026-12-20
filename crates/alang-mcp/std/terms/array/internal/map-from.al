(namespace array.internal)
(def map-from : (forall (a b e)
                  (-> (-> a (! e b))
                    (Array a)
                    (Array b)
                    Int
                    Int
                    (! [st exn div | e] Unit)))
  (fn (f s b i n)
    (if (>= i n)
      unit
      (let ((u (array-set! i (f (array-get i s)) b)))
        (map-from f s b (+ i 1) n)))))
