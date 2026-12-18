(namespace task)
(spec with-timeout : (forall (a e)
                       (-> Int a (-> Unit (! e a)) (! [exn async | e] a)))
  (prop example (fn () (eq (with-timeout 5 0 (fn () 7)) 7)))
  (prop quick
    (fn (ms x y) (eq (with-timeout (+ 1 (abs (% ms 50))) y (fn () x)) x))))
