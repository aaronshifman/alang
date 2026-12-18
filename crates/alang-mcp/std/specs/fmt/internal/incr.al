(namespace fmt.internal)
(spec incr : (-> (List Int) (! [] (List Int)))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (incr (ds "129")) (ds "130"))
          (Cons (eq (incr (ds "99")) (ds "100"))
            (Cons (eq (incr (ds "09")) (ds "10"))
              (Cons (eq (incr (ds "18")) (ds "19"))
                (Cons (eq (incr (Nil)) (ds "1")) (Nil)))))))))
  (prop length
    (fn (xs)
      (let ((ds (gen-digits xs)))
        (eq (length (incr ds))
          (if (all (fn (d) (eq d 9)) ds) (+ (length ds) 1) (length ds))))))
  (prop plus-one
    (fn (xs)
      (let ((ds (gen-digits xs)))
        (eq (digits-int (incr ds)) (+ (digits-int ds) 1))))))
