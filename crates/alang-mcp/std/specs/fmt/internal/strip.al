(namespace fmt.internal)
(spec strip : (-> (List Int) (! [] (List Int)))
  (prop all-zero
    (fn (k) (eq (strip (map (fn (_) 0) (range 0 (bit-and k 7)))) (Nil))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons (eq (strip (ds "00120")) (ds "120"))
          (Cons (eq (strip (ds "5")) (ds "5"))
            (Cons (eq (strip (ds "000")) (Nil))
              (Cons (eq (strip (Nil)) (Nil)) (Nil))))))))
  (prop strips
    (fn (k d xs)
      (let ((h (if (eq d 0) 1 d)))
        (eq
          (strip (append (map (fn (_) 0) (range 0 (bit-and k 7))) (Cons h xs)))
          (Cons h xs))))))
