(namespace fmt.internal)
(spec drop-zeros : (-> (List Int) (! [] (List Int)))
  (prop all-zero
    (fn (k)
      (eq (drop-zeros (map (fn (_) 0) (range 0 (bit-and k 7))))
        (Cons 0 (Nil)))))
  (prop examples
    (fn ()
      (all (fn (b) b)
        (Cons
          (eq (drop-zeros (Cons 0 (Cons 0 (Cons 1 (Cons 0 (Nil))))))
            (Cons 1 (Cons 0 (Nil))))
          (Cons
            (eq (drop-zeros (Cons 1 (Cons 0 (Nil)))) (Cons 1 (Cons 0 (Nil))))
            (Cons (eq (drop-zeros (Cons 0 (Cons 0 (Nil)))) (Cons 0 (Nil)))
              (Cons (eq (drop-zeros (Nil)) (Cons 0 (Nil))) (Nil))))))))
  (prop strips
    (fn (k d xs)
      (let ((h (if (eq d 0) 1 d)))
        (eq
          (drop-zeros
            (append (map (fn (_) 0) (range 0 (bit-and k 7))) (Cons h xs)))
          (Cons h xs))))))
