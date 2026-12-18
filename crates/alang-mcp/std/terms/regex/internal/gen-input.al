(namespace regex.internal)
(def gen-input : (-> (List Int) (! [exn] String))
  (fn (ys)
    (join ""
      (map
        (fn (y)
          (let ((k (abs (% y 4))))
            (if (eq k 0) "a" (if (eq k 1) "b" (if (eq k 2) "é" " ")))))
        (take 8 ys)))))
