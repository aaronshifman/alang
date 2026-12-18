(namespace regex.internal)
(def gen-ranges : (-> (List (Pair Int Int)) (! [exn] (List (Pair Int Int))))
  (fn (xs)
    (map
      (fn (p)
        (match p
          ((Pair x y)
            (let ((a (abs (% x 300)))) (Pair a (+ a (abs (% y 20))))))))
      xs)))
