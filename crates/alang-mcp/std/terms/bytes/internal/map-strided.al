(namespace bytes.internal)
(def map-strided : (forall (a e) (-> (-> Int (! e a)) Int Int Int (! [div | e] (List a)))) (fn (f i count step) (if (< 0 count) (let ((x (f i))) (Cons x (map-strided f (+ i step) (- count 1) step))) (Nil))))
