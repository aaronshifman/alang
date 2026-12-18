(namespace http.internal)
(def hex-size : (-> Int (! [exn] String))
  (fn (n)
    (let ((ds
            (fold
              (fn (acc i)
                (let ((d (% (shift-right (* 4 (- 15 i)) n) 16)))
                  (match acc
                    ((Nil) (if (eq d 0) acc (Cons d acc)))
                    (_ (Cons d acc)))))
              (Nil)
              (range 0 16))))
      (match ds
        ((Nil) "0")
        (_
          (from-chars
            (reverse
              (map (fn (d) (int->char (if (< d 10) (+ 48 d) (+ 87 d))))
                ds))))))))
